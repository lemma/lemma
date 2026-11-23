//! The static check of literal keys (`CORE.md` 6.5): in a keyed list literal,
//! duplicate keys and overlapping range keys are static errors.
//!
//! A key written as a literal is compared without evaluation. Two ends of a measure
//! compare when both units have a literal scale (by base magnitude), or when both
//! are written in one dynamic unit of one sizing instance (by magnitude: a positive
//! scale preserves order). Two dates or two times compare when both carry an offset
//! or neither does, since local values are placed in one zone (`CORE.md` 3.4). Any
//! other pair of ends that the check must compare is a static error: the rows could
//! overlap for some scale or zone.
//!
//! The check runs on a type-checked program, so the keys of one field have its type;
//! a key of another type is the type error the checker reports first.

use std::cmp::Ordering;

use crate::rational::{NumericOperation, RationalInteger};

use super::prim;
use super::term::{FamilyId, Literal, Op, Program, Scale, Term, TermId, UnitOwner};

/// Which instance sizes a literal end written in a dynamic unit.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Sizing {
    /// The definition that declares the list, which owns the family.
    Scope,
    /// The instance an owner term evaluates to.
    Term(TermId),
    /// The row the literal binds (a literal sized by the instance it binds).
    Row(usize),
}

#[derive(Debug, Clone)]
enum End {
    Literal(Literal),
    /// A measure in a unit with a literal scale, by its base magnitude.
    Base(RationalInteger),
    /// A measure in a dynamic unit, by its magnitude in that unit.
    Dynamic {
        magnitude: RationalInteger,
        family: FamilyId,
        unit: usize,
        sizing: Sizing,
    },
}

#[derive(Debug, Clone)]
enum Key {
    Scalar(End),
    Range(End, End),
}

/// Whether the keys of two rows conflict in one field.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Conflict {
    Yes,
    No,
    /// The literals cannot be ordered without evaluation; the reason says why.
    Unknown(String),
}

fn end(program: &Program, term: TermId, row: usize) -> Option<End> {
    match program.term(term) {
        Term::Literal(literal) => Some(End::Literal(literal.clone())),
        Term::MeasureLiteral {
            magnitude,
            family,
            unit,
            owner,
        } => Some(match &program.families[family.0].units[*unit].1 {
            Scale::Literal(factor) => End::Base(
                prim::rational(magnitude, NumericOperation::Multiply, factor)
                    .expect("BUG: a literal key's base magnitude is the product of two literals"),
            ),
            Scale::Term(_) => End::Dynamic {
                magnitude: magnitude.clone(),
                family: *family,
                unit: *unit,
                sizing: match owner {
                    UnitOwner::Scope => Sizing::Scope,
                    UnitOwner::Term(owner) => Sizing::Term(*owner),
                    UnitOwner::Callee => Sizing::Row(row),
                },
            },
        }),
        _ => None,
    }
}

fn key(program: &Program, term: TermId, row: usize) -> Option<Key> {
    match program.term(term) {
        Term::Op {
            op: Op::RangeOf,
            operands,
        } => Some(Key::Range(
            end(program, operands[0], row)?,
            end(program, operands[1], row)?,
        )),
        _ => end(program, term, row).map(Key::Scalar),
    }
}

fn order(left: &RationalInteger, right: &RationalInteger) -> Result<Ordering, String> {
    left.try_cmp(right).map_err(|failure| failure.to_string())
}

/// The order of two ends of one key field, or why it is not known statically.
/// Booleans and texts have no order, only equality: `Ok(None)` when they differ.
fn compare(left: &End, right: &End) -> Result<Option<Ordering>, String> {
    let anchored = "a date or time with an offset and one without";
    match (left, right) {
        (End::Literal(left), End::Literal(right)) => match (left, right) {
            (Literal::Bool(a), Literal::Bool(b)) => Ok((a == b).then_some(Ordering::Equal)),
            (Literal::Text(a), Literal::Text(b)) => Ok((a == b).then_some(Ordering::Equal)),
            (Literal::Number(a), Literal::Number(b)) | (Literal::Ratio(a), Literal::Ratio(b)) => {
                order(a, b).map(Some)
            }
            (Literal::Date(a), Literal::Date(b)) => match (a.offset_minutes, b.offset_minutes) {
                (Some(_), Some(_)) => a.compare(b).map(Some),
                (None, None) => a.in_zone(0).compare(&b.in_zone(0)).map(Some),
                _ => Err(anchored.to_string()),
            },
            (Literal::Time(a), Literal::Time(b)) => match (a.offset_minutes, b.offset_minutes) {
                (Some(_), Some(_)) => a.compare(b).map(Some),
                (None, None) => a.in_zone(0).compare(&b.in_zone(0)).map(Some),
                _ => Err(anchored.to_string()),
            },
            other => unreachable!("BUG: after type checking, the key literals {other:?} of one field have one type"),
        },
        (End::Base(a), End::Base(b)) => order(a, b).map(Some),
        (
            End::Dynamic {
                magnitude: a,
                family: family_a,
                unit: unit_a,
                sizing: sizing_a,
            },
            End::Dynamic {
                magnitude: b,
                family: family_b,
                unit: unit_b,
                sizing: sizing_b,
            },
        ) if family_a == family_b && unit_a == unit_b && sizing_a == sizing_b => {
            order(a, b).map(Some)
        }
        (End::Dynamic { .. }, _) | (_, End::Dynamic { .. }) => Err(
            "ends in a unit with a dynamic scale compare only with ends in that unit of the same instance"
                .to_string(),
        ),
        other => unreachable!("BUG: after type checking, the key ends {other:?} of one field have one type"),
    }
}

/// The ends of a range in ascending order, as construction stores them.
fn ascending<'a>(low: &'a End, high: &'a End) -> Result<(&'a End, &'a End), String> {
    Ok(match compare(low, high)? {
        Some(Ordering::Greater) => (high, low),
        _ => (low, high),
    })
}

fn conflict(left: &Key, right: &Key) -> Conflict {
    let decided = || -> Result<bool, String> {
        match (left, right) {
            (Key::Scalar(a), Key::Scalar(b)) => Ok(compare(a, b)? == Some(Ordering::Equal)),
            (Key::Range(a_low, a_high), Key::Range(b_low, b_high)) => {
                let (a_low, a_high) = ascending(a_low, a_high)?;
                let (b_low, b_high) = ascending(b_low, b_high)?;
                let less = |x: &End, y: &End| -> Result<bool, String> {
                    Ok(compare(x, y)? == Some(Ordering::Less))
                };
                let equal = |x: &End, y: &End| -> Result<bool, String> {
                    Ok(compare(x, y)? == Some(Ordering::Equal))
                };
                // Equal ranges are duplicates; otherwise the half-open ranges overlap
                // when their intersection is not empty.
                Ok((equal(a_low, b_low)? && equal(a_high, b_high)?)
                    || (less(a_low, b_high)?
                        && less(b_low, a_high)?
                        && less(a_low, a_high)?
                        && less(b_low, b_high)?))
            }
            other => unreachable!(
                "BUG: after type checking, the keys {other:?} of one field have one type"
            ),
        }
    };
    match decided() {
        Ok(true) => Conflict::Yes,
        Ok(false) => Conflict::No,
        Err(reason) => Conflict::Unknown(reason),
    }
}

/// The key term of `field` in a row, an application of the rows' definition: its
/// argument, else the parameter's default.
fn row_key(program: &Program, row: TermId, field: &str) -> Option<TermId> {
    let Term::Apply { def, args, .. } = program.term(row) else {
        return None;
    };
    let params = &program.def(*def).params;
    let index = params.iter().position(|param| param.name == field)?;
    args.iter()
        .find(|(bound, _)| *bound == index)
        .map(|(_, arg)| *arg)
        .or(params[index].default)
}

/// The static errors among the literal keys of `rows`, for the pairs with a row at
/// position `added` or later; the rows before it were checked when they were added.
/// Rows are numbered from 1. A row whose key is not all literals is not checked.
pub fn literal_key_errors(
    program: &Program,
    list: &str,
    rows: &[TermId],
    added: usize,
    fields: &[String],
) -> Vec<String> {
    let keys: Vec<Option<Vec<Key>>> = rows
        .iter()
        .enumerate()
        .map(|(row_index, row)| {
            fields
                .iter()
                .map(|field| key(program, row_key(program, *row, field)?, row_index))
                .collect()
        })
        .collect();
    let mut errors = Vec::new();
    for later in added.max(1)..keys.len() {
        let Some(later_key) = &keys[later] else {
            continue;
        };
        for (earlier, earlier_key) in keys.iter().enumerate().take(later) {
            let Some(earlier_key) = earlier_key else {
                continue;
            };
            let conflicts: Vec<Conflict> = earlier_key
                .iter()
                .zip(later_key)
                .map(|(a, b)| conflict(a, b))
                .collect();
            if conflicts.contains(&Conflict::No) {
                continue;
            }
            let rows = format!("rows {} and {} of '{list}'", earlier + 1, later + 1);
            match conflicts.iter().find_map(|conflict| match conflict {
                Conflict::Unknown(reason) => Some(reason),
                _ => None,
            }) {
                Some(reason) => errors.push(format!(
                    "The keys of {rows} cannot be checked for overlap without evaluation: {reason}."
                )),
                None if earlier_key.iter().any(|key| matches!(key, Key::Range(..))) => {
                    errors.push(format!("The {rows} have overlapping keys."))
                }
                None => errors.push(format!("The {rows} have the same key.")),
            }
        }
    }
    errors
}

#[cfg(test)]
mod tests {
    use super::literal_key_errors;
    use crate::term::{DefId, FamilyId, Op, ProgramBuilder, Scale, TermId, Type};

    /// A row definition `rate` with a range key `band` of family `weight` (units
    /// `kilogram` 1, `gram` 1/1000, and `crate` with a dynamic scale), and a text
    /// key `zone`.
    struct Rows {
        builder: ProgramBuilder,
        rate: DefId,
        weight: FamilyId,
    }

    const KILOGRAM: usize = 0;
    const GRAM: usize = 1;
    const CRATE: usize = 2;

    fn rows() -> Rows {
        let mut builder = ProgramBuilder::new();
        let rate = builder.def("rate");
        let weight = builder.family(rate);
        builder.unit(
            weight,
            "kilogram",
            Scale::Literal(crate::rational::rational_new(1, 1)),
        );
        builder.unit(
            weight,
            "gram",
            Scale::Literal(crate::rational::rational_new(1, 1000)),
        );
        let crate_size = builder.param(rate, "crate_size", Type::Number, None, Vec::new());
        builder.unit(weight, "crate", Scale::Term(crate_size));
        builder.param(
            rate,
            "band",
            Type::Range(Box::new(Type::Measure(weight))),
            None,
            Vec::new(),
        );
        builder.param(rate, "zone", Type::Text, None, Vec::new());
        Rows {
            builder,
            rate,
            weight,
        }
    }

    impl Rows {
        fn band(&mut self, low: (i64, i64, usize), high: (i64, i64, usize)) -> TermId {
            let weight = self.weight;
            let low = self.builder.callee_measure(low.0, low.1, weight, low.2);
            let high = self.builder.callee_measure(high.0, high.1, weight, high.2);
            self.builder.op(Op::RangeOf, vec![low, high])
        }

        fn row(&mut self, band: TermId, zone: &str) -> TermId {
            let zone = self.builder.text(zone);
            let name = format!("rates.{}", self.builder.term_count());
            self.builder
                .apply(self.rate, &name, vec![(1, band), (2, zone)])
        }

        fn errors(&self, rows: &[TermId], fields: &[&str]) -> Vec<String> {
            let fields: Vec<String> = fields.iter().map(|field| field.to_string()).collect();
            literal_key_errors(self.builder.program(), "rates", rows, 0, &fields)
        }
    }

    #[test]
    fn adjacent_half_open_ranges_do_not_overlap() {
        let mut rows = rows();
        let first = rows.band((0, 1, KILOGRAM), (2, 1, KILOGRAM));
        let second = rows.band((2000, 1, GRAM), (10, 1, KILOGRAM));
        let rows_terms = [rows.row(first, "north"), rows.row(second, "north")];
        assert_eq!(rows.errors(&rows_terms, &["band"]), Vec::<String>::new());
    }

    #[test]
    fn ranges_in_literal_units_overlap_by_base_magnitude() {
        let mut rows = rows();
        let first = rows.band((0, 1, KILOGRAM), (2, 1, KILOGRAM));
        // Written in descending order: construction swaps it to 1500 gram...5 kilogram.
        let second = rows.band((5, 1, KILOGRAM), (1500, 1, GRAM));
        let rows_terms = [rows.row(first, "north"), rows.row(second, "north")];
        assert_eq!(
            rows.errors(&rows_terms, &["band"]),
            vec!["The rows 1 and 2 of 'rates' have overlapping keys.".to_string()]
        );
    }

    #[test]
    fn an_empty_range_overlaps_nothing_but_its_duplicate() {
        let mut rows = rows();
        let wide = rows.band((0, 1, KILOGRAM), (5, 1, KILOGRAM));
        let empty = rows.band((1, 1, KILOGRAM), (1000, 1, GRAM));
        let rows_terms = [rows.row(wide, "north"), rows.row(empty, "north")];
        assert_eq!(rows.errors(&rows_terms, &["band"]), Vec::<String>::new());
        let again = rows.band((1000, 1, GRAM), (1, 1, KILOGRAM));
        let rows_terms = [rows.row(empty, "north"), rows.row(again, "south")];
        assert_eq!(
            rows.errors(&rows_terms, &["band"]),
            vec!["The rows 1 and 2 of 'rates' have overlapping keys.".to_string()]
        );
    }

    #[test]
    fn a_key_of_several_fields_conflicts_only_when_every_field_does() {
        let mut rows = rows();
        let first = rows.band((0, 1, KILOGRAM), (2, 1, KILOGRAM));
        let second = rows.band((1, 1, KILOGRAM), (3, 1, KILOGRAM));
        let rows_terms = [rows.row(first, "north"), rows.row(second, "south")];
        assert_eq!(
            rows.errors(&rows_terms, &["zone", "band"]),
            Vec::<String>::new()
        );
        assert_eq!(
            rows.errors(&rows_terms, &["band"]),
            vec!["The rows 1 and 2 of 'rates' have overlapping keys.".to_string()]
        );
    }

    #[test]
    fn equal_scalar_keys_are_duplicates() {
        let mut rows = rows();
        let first = rows.band((0, 1, KILOGRAM), (2, 1, KILOGRAM));
        let second = rows.band((2, 1, KILOGRAM), (3, 1, KILOGRAM));
        let rows_terms = [rows.row(first, "north"), rows.row(second, "north")];
        assert_eq!(
            rows.errors(&rows_terms, &["zone"]),
            vec!["The rows 1 and 2 of 'rates' have the same key.".to_string()]
        );
    }

    #[test]
    fn ends_in_a_dynamic_unit_of_different_rows_cannot_be_checked() {
        let mut rows = rows();
        let first = rows.band((0, 1, CRATE), (2, 1, CRATE));
        let second = rows.band((2, 1, CRATE), (3, 1, CRATE));
        let rows_terms = [rows.row(first, "north"), rows.row(second, "north")];
        assert_eq!(
            rows.errors(&rows_terms, &["band"]),
            vec!["The keys of rows 1 and 2 of 'rates' cannot be checked for overlap without evaluation: ends in a unit with a dynamic scale compare only with ends in that unit of the same instance.".to_string()]
        );
    }

    #[test]
    fn ends_in_a_dynamic_and_a_literal_unit_cannot_be_checked() {
        let mut rows = rows();
        let first = rows.band((0, 1, KILOGRAM), (2, 1, KILOGRAM));
        let second = rows.band((0, 1, CRATE), (2, 1, KILOGRAM));
        let rows_terms = [rows.row(first, "north"), rows.row(second, "north")];
        let errors = rows.errors(&rows_terms, &["band"]);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(
            errors[0].contains("cannot be checked for overlap without evaluation"),
            "{errors:?}"
        );
    }

    #[test]
    fn ends_in_one_dynamic_unit_of_one_instance_compare_by_magnitude() {
        let mut rows = rows();
        let weight = rows.weight;
        let shop = rows.builder.def("shop");
        let sizer = rows.builder.apply(rows.rate, "sizer", Vec::new());
        let instance = rows.builder.result(shop, "sizer");
        rows.builder.define(instance, sizer);
        let band = |rows: &mut Rows, low: i64, high: i64| {
            let low = rows.builder.measure(low, 1, weight, CRATE, Some(instance));
            let high = rows.builder.measure(high, 1, weight, CRATE, Some(instance));
            rows.builder.op(Op::RangeOf, vec![low, high])
        };
        let first = band(&mut rows, 0, 2);
        let second = band(&mut rows, 2, 4);
        let third = band(&mut rows, 3, 5);
        let rows_terms = [
            rows.row(first, "north"),
            rows.row(second, "north"),
            rows.row(third, "north"),
        ];
        assert_eq!(
            rows.errors(&rows_terms, &["band"]),
            vec!["The rows 2 and 3 of 'rates' have overlapping keys.".to_string()]
        );
    }

    #[test]
    fn local_and_anchored_dates_cannot_be_checked() {
        let mut builder = ProgramBuilder::new();
        let period = builder.def("period");
        builder.param(
            period,
            "span",
            Type::Range(Box::new(Type::Date)),
            None,
            Vec::new(),
        );
        let row = |builder: &mut ProgramBuilder, low: &str, high: &str, name: &str| {
            let low = builder.date(low);
            let high = builder.date(high);
            let span = builder.op(Op::RangeOf, vec![low, high]);
            builder.apply(period, name, vec![(0, span)])
        };
        let first = row(&mut builder, "2025-01-01", "2025-07-01", "p.1");
        let second = row(&mut builder, "2025-07-01", "2026-01-01", "p.2");
        let anchored = row(
            &mut builder,
            "2025-03-01T00:00Z",
            "2025-04-01T00:00Z",
            "p.3",
        );
        let fields = vec!["span".to_string()];
        let program = builder.program();
        assert_eq!(
            literal_key_errors(program, "periods", &[first, second], 0, &fields),
            Vec::<String>::new()
        );
        assert_eq!(
            literal_key_errors(program, "periods", &[first, second, anchored], 2, &fields),
            vec![
                "The keys of rows 1 and 3 of 'periods' cannot be checked for overlap without evaluation: a date or time with an offset and one without.".to_string(),
                "The keys of rows 2 and 3 of 'periods' cannot be checked for overlap without evaluation: a date or time with an offset and one without.".to_string(),
            ]
        );
    }
}
