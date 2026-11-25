//! The typing of primitives and of list operators (`CORE.md` 6.3).

use crate::ir::program::{
    Amount, Family, FamilyKind, IndexType, KeyPart, ListOperator, Magnitude, MeasureType, Operator,
    Program, Quantity, Sizing, Total, Ty,
};
use crate::ir::queries::is_comparison;
use crate::ir::types::{
    elements_fit, end_measure_of, ends_fit, fits, fits_in, has_ends, index_of, is, is_among, is_by,
    is_end_of, is_entry, is_family_kind, is_instance_of, is_instances, is_key_part, is_key_value,
    is_literal_unit, is_ordered, is_owned_as, is_unowned, key_fits, kind_of, length, listed_fits,
    measure_fits, measure_of, units_fit, Kind,
};
use crate::math::loops::{all, any};
use crate::math::rationals::is_exact;
use crate::planning::operators::row;
use crate::planning::paths::{is_origin, is_origin_of, is_several};

/// The type of the term fits.
pub fn has_type(program: &Program, e: usize, ty: &Ty) -> bool {
    e < program.terms.len() && fits(&program.terms[e].ty, ty)
}

/// The term has the kind.
pub fn has_kind(program: &Program, e: usize, kind: Kind) -> bool {
    e < program.terms.len() && is(&program.terms[e].ty, kind)
}

pub fn operand_is_instance(program: &Program, a: usize, definitions: &[usize]) -> bool {
    a < program.terms.len() && is_instance_of(&program.terms[a].ty, definitions)
}

fn operand_kind(program: &Program, e: usize) -> Option<Kind> {
    if e < program.terms.len() {
        kind_of(&program.terms[e].ty)
    } else {
        None
    }
}

fn row_gives(result: Option<Kind>, ty: &Ty) -> bool {
    match result {
        None => false,
        Some(kind) => is(ty, kind),
    }
}

fn unary_typed(program: &Program, operator: Operator, a: usize, ty: &Ty) -> bool {
    match operand_kind(program, a) {
        None => false,
        Some(a) => row_gives(row(operator, &[a]), ty),
    }
}

fn binary_typed(program: &Program, operator: Operator, a: usize, b: usize, ty: &Ty) -> bool {
    match operand_kind(program, a) {
        None => false,
        Some(a) => match operand_kind(program, b) {
            None => false,
            Some(b) => row_gives(row(operator, &[a, b]), ty),
        },
    }
}

fn sum_fits(a: usize, b: usize, length: Option<usize>) -> bool {
    match a.checked_add(b) {
        None => false,
        Some(n) => fits_in(n, length),
    }
}

/// 6.3: `++`.
fn append_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 2
        && operands[0] < program.terms.len()
        && operands[1] < program.terms.len()
        && elements_fit(&program.terms[operands[0]].ty, ty)
        && elements_fit(&program.terms[operands[1]].ty, ty)
        && sum_fits(
            length(&program.terms[operands[0]].ty),
            length(&program.terms[operands[1]].ty),
            ty.list,
        )
}

/// 6.3: `top`.
fn top_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 2
        && ty.list.is_some()
        && has_type(program, operands[0], ty)
        && has_kind(program, operands[1], Kind::Number)
}

fn is_scaling(operator: Operator) -> bool {
    matches!(
        operator,
        Operator::Multiply | Operator::Divide | Operator::Power
    )
}

/// The unit is one of both types, and literal when one of them has no known owner.
fn is_shared(family: &Family, a: &MeasureType, b: &MeasureType, i: usize) -> bool {
    is_among(&b.units, a.units[i])
        && ((is_by(&a.owned) && is_by(&b.owned)) || is_literal_unit(family, a.units[i]))
}

fn share_unit(family: &Family, a: &MeasureType, b: &MeasureType) -> bool {
    any(a.units.len(), |i| is_shared(family, a, b, i))
}

/// 6.3: two measures of one family that meet at shared units (4.2).
fn measures_meet(program: &Program, a: &MeasureType, b: &MeasureType) -> bool {
    a.family == b.family
        && a.family < program.families.len()
        && share_unit(&program.families[a.family], a, b)
}

fn meets_measure(program: &Program, a: &MeasureType, b: &Ty) -> bool {
    match measure_of(b) {
        None => false,
        Some(b) => measures_meet(program, a, b),
    }
}

fn types_meet(program: &Program, a: &Ty, b: &Ty) -> bool {
    match measure_of(a) {
        None => false,
        Some(a) => meets_measure(program, a, b),
    }
}

/// 6.3: a comparison of measures.
fn comparison_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 2
        && operands[0] < program.terms.len()
        && operands[1] < program.terms.len()
        && is(ty, Kind::Boolean)
        && types_meet(
            program,
            &program.terms[operands[0]].ty,
            &program.terms[operands[1]].ty,
        )
}

/// The kind of the base of the values of a type: that of a measure is a number (7.11).
fn base_kind_of(ty: &Ty) -> Option<Kind> {
    if measure_of(ty).is_some() {
        Some(Kind::Number)
    } else {
        kind_of(ty)
    }
}

fn operand_base(program: &Program, e: usize) -> Option<Kind> {
    if e < program.terms.len() {
        base_kind_of(&program.terms[e].ty)
    } else {
        None
    }
}

fn is_number(kind: Option<Kind>) -> bool {
    match kind {
        None => false,
        Some(kind) => crate::ir::types::same(kind, Kind::Number),
    }
}

/// The operator takes the base kinds of the operands to a number.
fn scales_to_number(program: &Program, operator: Operator, a: usize, b: usize) -> bool {
    match operand_base(program, a) {
        None => false,
        Some(a) => match operand_base(program, b) {
            None => false,
            Some(b) => is_number(row(operator, &[a, b])),
        },
    }
}

/// 6.3: a product or a quotient of measures and numbers, as a number.
fn scaling_typed(program: &Program, operator: Operator, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 2
        && is(ty, Kind::Number)
        && scales_to_number(program, operator, operands[0], operands[1])
}

/// 6.3: a primitive on measures whose result is none.
fn measures_typed(program: &Program, operator: Operator, operands: &[usize], ty: &Ty) -> bool {
    if is_comparison(operator) {
        comparison_typed(program, operands, ty)
    } else {
        is_scaling(operator) && scaling_typed(program, operator, operands, ty)
    }
}

fn plain_typed(program: &Program, operator: Operator, operands: &[usize], ty: &Ty) -> bool {
    table_typed(program, operator, operands, ty) || measures_typed(program, operator, operands, ty)
}

fn all_ends(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 2
        && operands[0] < program.terms.len()
        && operands[1] < program.terms.len()
        && is_end_of(&program.terms[operands[0]].ty, ty)
        && is_end_of(&program.terms[operands[1]].ty, ty)
}

/// 6.3: `lower` and `upper`.
fn end_of_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 1
        && operands[0] < program.terms.len()
        && ends_fit(&program.terms[operands[0]].ty, ty)
}

fn meets_ends(program: &Program, a: &MeasureType, range: &Ty) -> bool {
    match end_measure_of(range) {
        None => false,
        Some(b) => measures_meet(program, a, b),
    }
}

fn kind_has_ends(kind: Option<Kind>, range: &Ty) -> bool {
    match kind {
        None => false,
        Some(kind) => is_ordered(kind) && has_ends(range, kind),
    }
}

fn is_member_of(program: &Program, ty: &Ty, range: &Ty) -> bool {
    match measure_of(ty) {
        None => kind_has_ends(kind_of(ty), range),
        Some(m) => meets_ends(program, m, range),
    }
}

/// 6.3: `member`.
fn member_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 2
        && operands[0] < program.terms.len()
        && operands[1] < program.terms.len()
        && is(ty, Kind::Boolean)
        && is_member_of(
            program,
            &program.terms[operands[0]].ty,
            &program.terms[operands[1]].ty,
        )
}

fn is_of_kind(program: &Program, e: usize, kind: FamilyKind) -> bool {
    match operand_measure(program, e) {
        None => false,
        Some(m) => is_family_kind(&program.families, m.family, kind),
    }
}

/// 6.3: a shift by a measure of a family of the kind.
fn shift_typed(program: &Program, operands: &[usize], kind: FamilyKind, ty: &Ty) -> bool {
    operands.len() == 2
        && is(ty, Kind::Date)
        && has_kind(program, operands[0], Kind::Date)
        && is_of_kind(program, operands[1], kind)
}

/// 8.2: the calendar year, month or week of a date.
fn calendar_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    operands.len() == 1 && has_kind(program, operands[0], Kind::Date) && has_ends(ty, Kind::Date)
}

fn key_part_typed(program: &Program, operands: &[usize], key: &[KeyPart], i: usize) -> bool {
    operands[i + 1] < program.terms.len() && is_key_part(&program.terms[operands[i + 1]].ty, key[i])
}

/// The operands after the first are the parts of a key.
fn key_parts_typed(program: &Program, operands: &[usize], key: &[KeyPart]) -> bool {
    all(key.len(), |i| key_part_typed(program, operands, key, i))
}

fn key_value_typed(program: &Program, operands: &[usize], key: &[KeyPart], i: usize) -> bool {
    operands[i + 1] < program.terms.len()
        && is_key_value(&program.terms[operands[i + 1]].ty, key[i])
}

/// The operands after the first match the parts of a key.
fn key_values_typed(program: &Program, operands: &[usize], key: &[KeyPart]) -> bool {
    all(key.len(), |i| key_value_typed(program, operands, key, i))
}

fn entry_of(program: &Program, operands: &[usize], index: &IndexType) -> bool {
    1 <= index.length
        && operands.len() - 1 == index.key.len()
        && operand_is_instance(program, operands[0], &index.definitions)
        && key_parts_typed(program, operands, &index.key)
}

/// 6.3: `entry`.
fn entry_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    match index_of(ty) {
        None => false,
        Some(index) => !operands.is_empty() && entry_of(program, operands, index),
    }
}

fn lookup_in(program: &Program, operands: &[usize], index: &IndexType, ty: &Ty) -> bool {
    operands.len() - 1 == index.key.len()
        && is_instances(ty, &index.definitions)
        && key_values_typed(program, operands, &index.key)
}

fn lookup_of(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    match index_of(&program.terms[operands[0]].ty) {
        None => false,
        Some(index) => lookup_in(program, operands, index, ty),
    }
}

/// 6.3: `lookup`.
fn lookup_typed(program: &Program, operands: &[usize], ty: &Ty) -> bool {
    !operands.is_empty() && operands[0] < program.terms.len() && lookup_of(program, operands, ty)
}

/// 6.3, primitive, `++` and `top`.
pub fn primitive_typed(program: &Program, operator: Operator, operands: &[usize], ty: &Ty) -> bool {
    match operator {
        Operator::Append => append_typed(program, operands, ty),
        Operator::Top => top_typed(program, operands, ty),
        Operator::Entry => entry_typed(program, operands, ty),
        Operator::Lookup => lookup_typed(program, operands, ty),
        Operator::Range => all_ends(program, operands, ty),
        Operator::Lower => end_of_typed(program, operands, ty),
        Operator::Upper => end_of_typed(program, operands, ty),
        Operator::Member => member_typed(program, operands, ty),
        Operator::ShiftDuration => shift_typed(program, operands, FamilyKind::Duration, ty),
        Operator::ShiftCalendar => shift_typed(program, operands, FamilyKind::Calendar, ty),
        Operator::CalendarYear => calendar_typed(program, operands, ty),
        Operator::CalendarMonth => calendar_typed(program, operands, ty),
        Operator::CalendarWeek => calendar_typed(program, operands, ty),
        _ => plain_typed(program, operator, operands, ty),
    }
}

/// The operator table (8.2).
fn table_typed(program: &Program, operator: Operator, operands: &[usize], ty: &Ty) -> bool {
    if operands.len() == 1 {
        unary_typed(program, operator, operands[0], ty)
    } else if operands.len() == 2 {
        binary_typed(program, operator, operands[0], operands[1], ty)
    } else {
        false
    }
}

fn is_unit_of(program: &Program, m: &MeasureType, unit: usize) -> bool {
    m.family < program.families.len()
        && is_among(&m.units, unit)
        && (is_by(&m.owned) || is_literal_unit(&program.families[m.family], unit))
}

/// 6.3: a measure literal.
pub fn quantity_typed(program: &Program, q: &Quantity, ty: &Ty) -> bool {
    match measure_of(ty) {
        None => false,
        Some(m) => {
            is_exact(&q.number)
                && m.family == q.family
                && is_unit_of(program, m, q.unit)
                && is_origin(program, q.owner, &m.owned)
        }
    }
}

fn magnitude_of(program: &Program, m: &MeasureType, magnitude: Magnitude) -> bool {
    m.family == magnitude.family && is_unit_of(program, m, magnitude.unit)
}

/// 6.3: a magnitude in a unit.
pub fn magnitude_typed(program: &Program, magnitude: Magnitude, ty: &Ty) -> bool {
    magnitude.measure < program.terms.len()
        && is(ty, Kind::Number)
        && match measure_of(&program.terms[magnitude.measure].ty) {
            None => false,
            Some(m) => magnitude_of(program, m, magnitude),
        }
}

/// The operand is a measure of the type, or of its family and units with no owner.
fn keeps(program: &Program, e: usize, m: &MeasureType) -> bool {
    match operand_measure(program, e) {
        None => false,
        Some(a) => {
            units_fit(a, m) && is_owned_as(&a.owned, &m.owned) && measures_meet(program, a, m)
        }
    }
}

fn operand_measure(program: &Program, e: usize) -> Option<&MeasureType> {
    if e < program.terms.len() {
        measure_of(&program.terms[e].ty)
    } else {
        None
    }
}

fn is_kept(program: &Program, e: usize, m: &MeasureType) -> bool {
    match operand_measure(program, e) {
        None => false,
        Some(a) => measure_fits(a, m),
    }
}

fn keeps_at(program: &Program, operands: &[usize], m: &MeasureType, i: usize) -> bool {
    keeps(program, operands[i], m)
}

/// Every operand is a measure of the type, or of its family and units with no owner, and meets the
/// type.
fn all_keep(program: &Program, operands: &[usize], m: &MeasureType) -> bool {
    all(operands.len(), |i| keeps_at(program, operands, m, i))
}

fn is_additive(operator: Operator) -> bool {
    matches!(operator, Operator::Add | Operator::Subtract)
}

fn is_rounding(operator: Operator) -> bool {
    matches!(
        operator,
        Operator::Round | Operator::Floor | Operator::Ceiling
    )
}

/// The operator is of measures of one family (6.3), with this number of operands.
fn is_of_family(operator: Operator, count: usize) -> bool {
    (is_additive(operator) && count == 2)
        || (is_rounding(operator) && (count == 1 || count == 2))
        || (matches!(operator, Operator::Absolute) && count == 1)
}

fn is_numeric_operand(program: &Program, e: usize) -> bool {
    has_kind(program, e, Kind::Number) || has_kind(program, e, Kind::Ratio)
}

/// The other operand of a product or a quotient that keeps the measure is a number or a ratio.
fn scales_kept(program: &Program, operator: Operator, operands: &[usize], j: usize) -> bool {
    operands.len() == 2
        && match operator {
            Operator::Multiply => is_numeric_operand(program, operands[1 - j]),
            Operator::Divide => j == 0 && is_numeric_operand(program, operands[1]),
            _ => false,
        }
}

/// 6.3, `keep`.
fn keep_typed(
    program: &Program,
    operator: Operator,
    operands: &[usize],
    j: usize,
    m: &MeasureType,
) -> bool {
    !is_several(&m.owned)
        && j < operands.len()
        && is_kept(program, operands[j], m)
        && ((is_of_family(operator, operands.len())
            && (j == 0 || is_additive(operator))
            && all_keep(program, operands, m))
            || (j < 2 && scales_kept(program, operator, operands, j)))
}

fn units_kept(program: &Program, operands: &[usize], m: &MeasureType, i: usize) -> bool {
    match operand_measure(program, operands[i]) {
        None => false,
        Some(a) => units_fit(a, m),
    }
}

fn all_units_kept(program: &Program, operands: &[usize], m: &MeasureType) -> bool {
    all(operands.len(), |i| units_kept(program, operands, m, i))
}

/// 6.3, `loose` and `fresh`.
fn fresh_typed(
    program: &Program,
    operator: Operator,
    operands: &[usize],
    owner: Option<usize>,
    m: &MeasureType,
) -> bool {
    (is_several(&m.owned)
        && owner.is_none()
        && is_of_family(operator, operands.len())
        && all_units_kept(program, operands, m))
        || (is_scaling(operator)
            && operands.len() == 2
            && scales_to_number(program, operator, operands[0], operands[1])
            && is_origin(program, owner, &m.owned))
}

fn is_date_range(program: &Program, e: usize) -> bool {
    e < program.terms.len() && has_ends(&program.terms[e].ty, Kind::Date)
}

/// 6.3: a span, as a measure of a family of the kind.
fn span_typed(
    program: &Program,
    operands: &[usize],
    owner: Option<usize>,
    kind: FamilyKind,
    m: &MeasureType,
) -> bool {
    operands.len() == 1
        && is_date_range(program, operands[0])
        && is_family_kind(&program.families, m.family, kind)
        && is_origin(program, owner, &m.owned)
}

fn made_typed(
    program: &Program,
    operator: Operator,
    operands: &[usize],
    owner: Option<usize>,
    m: &MeasureType,
) -> bool {
    match operator {
        Operator::SpanDuration => span_typed(program, operands, owner, FamilyKind::Duration, m),
        Operator::SpanCalendar => span_typed(program, operands, owner, FamilyKind::Calendar, m),
        _ => fresh_typed(program, operator, operands, owner, m),
    }
}

fn sizing_typed(
    program: &Program,
    operator: Operator,
    operands: &[usize],
    sizing: Sizing,
    m: &MeasureType,
) -> bool {
    match sizing {
        Sizing::Keep(j) => keep_typed(program, operator, operands, j, m),
        Sizing::Fresh(family, owner) => {
            m.family == family && made_typed(program, operator, operands, owner, m)
        }
    }
}

/// 6.3: a primitive whose result is a measure.
pub fn sized_typed(
    program: &Program,
    operator: Operator,
    operands: &[usize],
    sizing: Sizing,
    ty: &Ty,
) -> bool {
    match measure_of(ty) {
        None => false,
        Some(m) => sizing_typed(program, operator, operands, sizing, m),
    }
}

/// 6.3: a sum of measures of a family.
fn total_measure_typed(
    program: &Program,
    family: usize,
    owner: Option<usize>,
    body: usize,
    m: &MeasureType,
) -> bool {
    m.family == family
        && match owner {
            None => {
                (is_several(&m.owned) && units_kept(program, &[body], m, 0))
                    || (is_unowned(&m.owned) && is_kept(program, body, m))
            }
            Some(e) => is_origin_of(program, e, &m.owned) && is_kept(program, body, m),
        }
}

fn total_typed(
    program: &Program,
    family: usize,
    owner: Option<usize>,
    body: usize,
    ty: &Ty,
) -> bool {
    match measure_of(ty) {
        None => false,
        Some(m) => total_measure_typed(program, family, owner, body, m),
    }
}

fn sum_typed(program: &Program, total: Total, body: usize, ty: &Ty) -> bool {
    match total {
        Total::Amount(amount) => amount_typed(program, amount, body, ty),
        Total::Loose(family) => total_typed(program, family, None, body, ty),
        Total::Owned(family, e) => total_typed(program, family, Some(e), body, ty),
    }
}

fn amount_typed(program: &Program, amount: Amount, body: usize, ty: &Ty) -> bool {
    is(ty, amount_kind(amount)) && has_kind(program, body, amount_kind(amount))
}

fn amount_kind(amount: Amount) -> Kind {
    match amount {
        Amount::Number => Kind::Number,
        Amount::Ratio => Kind::Ratio,
    }
}

fn has_order(program: &Program, e: usize) -> bool {
    is_ordered_kind(operand_kind(program, e)) || operand_measure(program, e).is_some()
}

fn is_ordered_kind(kind: Option<Kind>) -> bool {
    match kind {
        None => false,
        Some(kind) => is_ordered(kind),
    }
}

/// 6.3: a list operator, for its list and its body.
pub fn operator_typed(
    program: &Program,
    operator: ListOperator,
    list: &Ty,
    body: usize,
    ty: &Ty,
) -> bool {
    match operator {
        ListOperator::Map => listed_fits(&program.terms[body].ty, length(list), ty),
        ListOperator::Filter => fits(list, ty) && has_kind(program, body, Kind::Boolean),
        ListOperator::Sort(_) => fits(list, ty) && has_order(program, body),
        ListOperator::Find(y) => has_type(program, y, ty) && has_kind(program, body, Kind::Boolean),
        ListOperator::Junction(_) => {
            is(ty, Kind::Boolean) && has_kind(program, body, Kind::Boolean)
        }
        ListOperator::Sum(total) => sum_typed(program, total, body, ty),
        ListOperator::Product(amount) => amount_typed(program, amount, body, ty),
        ListOperator::Unique => is(ty, Kind::Boolean) && is_entry(&program.terms[body].ty),
        ListOperator::Index => index_typed(length(list), &program.terms[body].ty, ty),
    }
}

/// 6.3: `index`, of entries.
fn index_typed(length: usize, body: &Ty, ty: &Ty) -> bool {
    is_entry(body)
        && match index_of(ty) {
            None => false,
            Some(index) => length <= index.length && entry_fits(body, index),
        }
}

fn entry_fits(body: &Ty, index: &IndexType) -> bool {
    match index_of(body) {
        None => false,
        Some(entry) => key_fits(entry, index),
    }
}
