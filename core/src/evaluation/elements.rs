//! The rules of list operators (`CORE.md` 7.10).

use crate::evaluation::analyses::{dependent, fixed, junction_analysis, settled, strict_all};
use crate::evaluation::answer::Read;
use crate::evaluation::choices::{fold_branches, no_branches, read_branches, Branches};
use crate::evaluation::lists::{copied, mapped};
use crate::evaluation::steps::{
    append_reads, conclude_list, instance_of, place_in, project_field, strict_analysis, Elements,
    State, Step, Strictly,
};
use crate::evaluation::table::{find, with_read, Conclusion, Table};
use crate::evaluation::values::{Analysis, Element, Message, Outcome, Place, Reason, Value};
use crate::evaluation::walks::{no_operands, walk_operands, Mode, Operands};
use crate::ir::program::{Each, ListOperator, Total};
use crate::planning::layout::Layout;

/// The owner of a sum: the entry of its path, and the instance it is (7.10).
#[derive(Clone, Copy)]
struct Owner {
    head: Option<usize>,
    owner: Option<usize>,
}

/// What depends on the owner.
fn owned_rest(table: &Table, owner: Owner, rest: Analysis) -> Analysis {
    match owner.head {
        None => rest,
        Some(head) => dependent(&table.entries[head].analysis, &rest),
    }
}

fn owned_reads(owner: Owner, reads: &[Read]) -> Vec<Read> {
    match owner.head {
        None => append_reads(Vec::new(), reads),
        Some(head) => append_reads(with_read(Vec::new(), head, true), reads),
    }
}

/// What the walk over the elements concludes.
fn conclude_elements(
    table: &Table,
    operator: ListOperator,
    owner: Owner,
    elements: &[Element],
    reads: &[Read],
) -> Analysis {
    match operator {
        ListOperator::Filter => strict_analysis(
            strict_all(&table.entries, reads),
            Strictly::Filter(elements),
        ),
        ListOperator::Sort(descending) => strict_analysis(
            strict_all(&table.entries, reads),
            Strictly::Sort(descending, elements),
        ),
        ListOperator::Sum(total) => strict_analysis(
            strict_all(&table.entries, reads),
            Strictly::Sum(total, owner.owner),
        ),
        ListOperator::Product(kind) => {
            strict_analysis(strict_all(&table.entries, reads), Strictly::Product(kind))
        }
        ListOperator::Junction(absorbing) => junction_analysis(absorbing, &table.entries, reads),
        ListOperator::Unique => {
            strict_analysis(strict_all(&table.entries, reads), Strictly::Unique)
        }
        ListOperator::Index => strict_analysis(strict_all(&table.entries, reads), Strictly::Index),
        _ => panic!("BUG: the list operator has no walk"),
    }
}

fn mode_of(operator: ListOperator) -> Mode {
    match operator {
        ListOperator::Junction(absorbing) => Mode::Junction(absorbing),
        _ => Mode::Strict,
    }
}

fn walk_elements(
    layout: &Layout,
    table: &Table,
    each: Each,
    owner: Owner,
    list: usize,
    elements: &[Element],
    state: Elements,
) -> Step {
    let operands = Operands::Frames(state.first, elements.len(), each.body);
    let walked = walk_operands(layout, table, mode_of(each.operator), operands, state.walk);
    match walked.need {
        Some(place) => Step::Need(
            place,
            State::Elements(Elements {
                first: state.first,
                walk: walked.walk,
                choosing: state.choosing,
            }),
        ),
        None => conclude_list(
            table,
            list,
            &owned_rest(
                table,
                owner,
                conclude_elements(table, each.operator, owner, elements, &walked.walk.reads),
            ),
            &owned_reads(owner, &walked.walk.reads),
        ),
    }
}

/// 7.10: `find`.
fn find_element(
    layout: &Layout,
    table: &Table,
    y: usize,
    body: usize,
    list: usize,
    elements: &[Element],
    state: Elements,
) -> Step {
    let branches = Branches::Frames(state.first, elements.len(), body, y);
    let scanning = read_branches(layout, table, branches, state.choosing);
    match scanning.need {
        Some(place) => Step::Need(
            place,
            State::Elements(Elements {
                first: state.first,
                walk: state.walk,
                choosing: scanning.choosing,
            }),
        ),
        None => match scanning.choosing.end {
            Some(end) => conclude_list(
                table,
                list,
                &fold_branches(table, &scanning.choosing.unsettled, end),
                &scanning.choosing.reads,
            ),
            None => panic!("BUG: a choice ends without an end"),
        },
    }
}

/// A sum whose owner is read before its elements.
fn owned_elements(
    layout: &Layout,
    table: &Table,
    each: Each,
    place: Place,
    list: usize,
    elements: &[Element],
    state: Elements,
) -> Step {
    match find(layout, table, place) {
        None => Step::Need(place, State::Elements(state)),
        Some(head) => match instance_of(&table.entries[head].analysis.outcome) {
            None => conclude_list(
                table,
                list,
                &table.entries[head].analysis,
                &with_read(Vec::new(), head, true),
            ),
            Some(w) => {
                let owner = Owner {
                    head: Some(head),
                    owner: Some(w),
                };
                walk_elements(layout, table, each, owner, list, elements, state)
            }
        },
    }
}

/// The term of the owner of a sum.
fn total_owner(operator: ListOperator) -> Option<usize> {
    match operator {
        ListOperator::Sum(Total::Owned(_, e)) => Some(e),
        _ => None,
    }
}

fn walk_of_elements(
    layout: &Layout,
    table: &Table,
    each: Each,
    frame: usize,
    list: usize,
    elements: &[Element],
    state: Elements,
) -> Step {
    match place_in(frame, total_owner(each.operator)) {
        None => {
            let none = Owner {
                head: None,
                owner: None,
            };
            walk_elements(layout, table, each, none, list, elements, state)
        }
        Some(place) => owned_elements(layout, table, each, place, list, elements, state),
    }
}

/// A list operator whose frames are made.
fn each_element(
    layout: &Layout,
    table: &Table,
    each: Each,
    frame: usize,
    list: usize,
    elements: &[Element],
    state: Elements,
) -> Step {
    match each.operator {
        ListOperator::Map => conclude_list(
            table,
            list,
            &settled(Value::List(mapped(state.first, elements.len(), each.body))),
            &state.walk.reads,
        ),
        ListOperator::Find(y) => find_element(layout, table, y, each.body, list, elements, state),
        _ => walk_of_elements(layout, table, each, frame, list, elements, state),
    }
}

pub fn elements_from(first: usize) -> Elements {
    Elements {
        first,
        walk: no_operands(),
        choosing: no_branches(),
    }
}

/// A list operator with the value of its list.
fn each_of(
    layout: &Layout,
    table: &Table,
    each: Each,
    frame: usize,
    list: usize,
    elements: &[Element],
    state: State,
) -> Step {
    match state {
        State::Start => Step::Elements(each.scope, copied(elements)),
        State::Elements(state) => each_element(layout, table, each, frame, list, elements, state),
        _ => panic!("BUG: the state is not of a list operator"),
    }
}

/// 7.10, 10.3: a list operator.
pub fn each_list(layout: &Layout, table: &Table, each: Each, operand: Place, state: State) -> Step {
    match find(layout, table, operand) {
        None => Step::Need(operand, state),
        Some(list) => match &table.entries[list].analysis.outcome {
            Outcome::Value(Value::List(elements)) => {
                each_of(layout, table, each, operand.frame, list, elements, state)
            }
            _ => Step::Done(Conclusion {
                analysis: table.entries[list].analysis.clone(),
                reads: with_read(Vec::new(), list, true),
            }),
        },
    }
}

/// An element of a list, which is forced.
fn force(layout: &Layout, table: &Table, list: usize, element: &Element) -> Step {
    match element {
        Element::Ready(item) => conclude_list(
            table,
            list,
            &settled(Value::Item(item.clone())),
            &no_operands().reads,
        ),
        Element::Place(place) => project_field(layout, table, list, *place),
    }
}

fn force_end(
    layout: &Layout,
    table: &Table,
    last: bool,
    list: usize,
    elements: &[Element],
) -> Step {
    if elements.is_empty() {
        conclude_list(
            table,
            list,
            &fixed(Reason::Computation(Message::ListEmpty)),
            &no_operands().reads,
        )
    } else {
        force(
            layout,
            table,
            list,
            &elements[end_index(last, elements.len())],
        )
    }
}

fn end_index(last: bool, count: usize) -> usize {
    if last {
        count - 1
    } else {
        0
    }
}

/// 7.10, 10.3: `first` and `last`.
pub fn end(layout: &Layout, table: &Table, last: bool, operand: Place) -> Step {
    match find(layout, table, operand) {
        None => Step::Need(operand, State::Start),
        Some(list) => match &table.entries[list].analysis.outcome {
            Outcome::Value(Value::List(elements)) => force_end(layout, table, last, list, elements),
            _ => Step::Done(Conclusion {
                analysis: table.entries[list].analysis.clone(),
                reads: with_read(Vec::new(), list, true),
            }),
        },
    }
}
