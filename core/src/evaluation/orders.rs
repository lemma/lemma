//! The orders of values (`CORE.md` 8.1).

use crate::evaluation::values::{End, Item};
use crate::ir::program::Operator;
use crate::math::calendar::{compare_dates, compare_times};
use crate::math::orders::{is_greater, is_less, Order};
use crate::math::rationals;

/// `lt`, `le`, `gt`, `ge` and `is` of an order (8.2).
pub fn holds(operator: Operator, order: Order) -> bool {
    let less = is_less(order);
    let greater = is_greater(order);
    match operator {
        Operator::Less => less,
        Operator::AtMost => !greater,
        Operator::Greater => greater,
        Operator::AtLeast => !less,
        Operator::Is => !less && !greater,
        _ => panic!("BUG: the operator is not of an order"),
    }
}

/// An end as a value.
pub fn end_item(end: &End) -> Item {
    match end {
        End::Number(q) => Item::Number(q.clone()),
        End::Ratio(q) => Item::Ratio(q.clone()),
        End::Date(d) => Item::Date(*d),
        End::Time(t) => Item::Time(*t),
        End::Measure(m) => Item::Measure(m.clone()),
    }
}

/// The order of the bases of two values, when they have one (8.1).
pub fn compare_items(a: &Item, b: &Item) -> Option<Order> {
    match (a, b) {
        (Item::Number(a), Item::Number(b)) => Some(rationals::compare(a, b)),
        (Item::Ratio(a), Item::Ratio(b)) => Some(rationals::compare(a, b)),
        (Item::Date(a), Item::Date(b)) => Some(compare_dates(*a, *b)),
        (Item::Time(a), Item::Time(b)) => compare_times(*a, *b),
        (Item::Measure(a), Item::Measure(b)) => {
            Some(rationals::compare(&a.magnitude, &b.magnitude))
        }
        _ => panic!("BUG: two values are of no ordered kind"),
    }
}
