//! Physical vector layout and allocation for Core's checked growth operations.

use super::RequestError;
use crate::verified::eval::storage::{Stop, Storage};

pub(super) enum Allocation {
    Exact,
    Growing,
}

impl Storage for Allocation {
    fn layout<T>(&self, values: &mut Vec<T>) -> (usize, usize) {
        (values.capacity(), size_of::<T>())
    }

    fn grow<T>(&mut self, values: &mut Vec<T>, count: usize) -> bool {
        let additional = count - values.len();
        // An allocator may refuse spare capacity while the required size still fits.
        if matches!(self, Self::Growing) && values.try_reserve(additional).is_ok() {
            return true;
        }
        values.try_reserve_exact(additional).is_ok()
    }
}

impl From<Stop> for RequestError {
    fn from(reason: Stop) -> Self {
        match reason {
            Stop::Index => Self::IndexOverflow,
            Stop::Layout => Self::LayoutOverflow,
            Stop::Refused => Self::AllocationRefused,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verified::eval::{request::Request, storage};

    struct RefuseAfter {
        remaining: usize,
        calls: usize,
    }

    impl Storage for RefuseAfter {
        fn layout<T>(&self, values: &mut Vec<T>) -> (usize, usize) {
            Allocation::Exact.layout(values)
        }

        fn grow<T>(&mut self, values: &mut Vec<T>, count: usize) -> bool {
            self.calls += 1;
            if self.remaining == 0 {
                return false;
            }
            self.remaining -= 1;
            Allocation::Exact.grow(values, count)
        }
    }

    #[test]
    fn root_and_nested_stack_refusals_return_no_partial_answer() {
        use super::super::tests::{earned, taxes, HOST};
        use crate::verified::eval::{self, context::Ctx, outcome::same_place, outcome::Outcome};

        let plan = taxes().load(HOST).expect("admitted tax program");
        for remaining in [0, 1] {
            let (mut heap, request, _) = earned(100).finish().unwrap();
            let ctx = Ctx::new(&plan.prepared, &request);
            assert!(eval::intake(ctx, &mut heap, plan.limits.rows));
            let host = RefuseAfter {
                remaining,
                calls: 0,
            };
            assert!(matches!(
                eval::try_eval_with_roots(ctx, &mut heap, host),
                Err(Stop::Refused)
            ));
        }

        for input in [earned(100), super::super::Input::default()] {
            let (mut heap, request, _) = input.finish().unwrap();
            let ctx = Ctx::new(&plan.prepared, &request);
            assert!(eval::intake(ctx, &mut heap, plan.limits.rows));
            let mut reference = super::super::request_heap(&heap, heap.cells.len());
            let (expected, roots) = eval::eval_with_roots(ctx, &mut reference);
            let Ok((actual, places)) =
                eval::try_eval_with_roots(ctx, &mut heap, Allocation::Growing)
            else {
                panic!("unexpected allocation refusal");
            };
            assert_eq!(places.len(), roots.len());
            for (p, q) in places.into_iter().zip(roots) {
                assert!(same_place(p, q));
            }
            assert_eq!(actual.entries.len(), expected.entries.len());
            for (a, b) in actual.entries.iter().zip(&expected.entries) {
                assert!(same_place(a.place, b.place));
                match (a.outcome, b.outcome) {
                    (Outcome::Val(x), Outcome::Val(y))
                    | (Outcome::Violation(x), Outcome::Violation(y)) => assert_eq!(x, y),
                    _ => panic!("stack policy changed the outcome"),
                }
            }
        }
    }

    #[test]
    fn restart_recreates_shared_paths_and_indexes_without_evaluation_cells() {
        use super::super::{request_heap, Input};
        use crate::verified::eval::heap::{Cell, Draft, Seg};

        let mut input = Input::default();
        input.paths.push(vec![Seg::Application(2), Seg::Label(5)]);
        for row in 1..=32 {
            let item = input.extend_path(0, vec![Seg::Position(row)]);
            input.extend_path(item, vec![Seg::Label(7)]);
        }
        input.paths.push(vec![
            Seg::Application(2),
            Seg::Label(5),
            Seg::Position(32),
            Seg::Label(7),
        ]);
        let (mut heap, _, _) = input.finish().unwrap();
        let paths = heap.cells.len();
        assert_eq!(paths, 67);
        let slots = heap.index.slots.clone();
        for row in 33..=160 {
            heap.intern(Draft::PathPush(2, Seg::Position(row)));
        }
        heap.intern(Draft::Bool(true));
        assert!(heap.index.slots.len() > slots.len());

        let restored = request_heap(&heap, paths);
        assert_eq!(restored.cells.len(), paths);
        assert_eq!(restored.index.slots, slots);
        assert_eq!(restored.find(Draft::PathEnd), Some(0));
        for (i, cell) in heap.cells[1..paths].iter().enumerate() {
            let Cell::PathPush(parent, part) = cell else {
                panic!("unexpected request cell");
            };
            assert_eq!(restored.find(Draft::PathPush(*parent, *part)), Some(i + 1));
        }
        assert_eq!(restored.find(Draft::PathPush(2, Seg::Position(33))), None);
        assert_eq!(restored.find(Draft::Bool(true)), None);
    }

    #[test]
    fn total_restart_preserves_root_explanations_for_values_and_violations() {
        use super::super::tests::{earned, taxes, HOST};
        use crate::verified::eval::{self, context::Ctx, outcome::same_place, outcome::Outcome};

        let plan = taxes().load(HOST).expect("admitted tax program");
        for input in [earned(100), super::super::Input::default()] {
            let (mut heap, request, _) = input.finish().unwrap();
            let ctx = Ctx::new(&plan.prepared, &request);
            assert!(eval::intake(ctx, &mut heap, plan.limits.rows));
            let paths = heap.cells.len();
            let Ok((ordinary, roots)) =
                eval::try_eval_with_roots(ctx, &mut heap, Allocation::Growing)
            else {
                panic!("unexpected allocation refusal");
            };
            let mut initial = super::super::request_heap(&heap, paths);
            let total = eval::total(ctx, &mut initial);
            assert!(!roots.is_empty());
            for root in roots {
                let before = eval::explain(ctx, &mut heap, &ordinary, root);
                let after = eval::explain(ctx, &mut initial, &total, root);
                assert!(!before.is_empty());
                assert_eq!(before.len(), after.len());
                for (a, b) in before.into_iter().zip(after) {
                    assert!(same_place(a.place, b.place));
                    match (a.outcome, b.outcome) {
                        (Outcome::Val(x), Outcome::Val(y))
                        | (Outcome::Violation(x), Outcome::Violation(y)) => assert_eq!(x, y),
                        _ => panic!("a restart changed the outcome"),
                    }
                    assert_eq!(a.reads.len(), b.reads.len());
                    for (left, right) in a.reads.into_iter().zip(b.reads) {
                        assert!(same_place(left, right));
                    }
                }
            }
        }
    }

    #[test]
    fn stacks_preserve_live_entries_on_refusal_and_reuse_popped_slots() {
        use crate::verified::eval::{
            outcome::Place,
            stacks::{IdStack, Pending, PlaceStack},
        };
        let mut host = RefuseAfter {
            remaining: 0,
            calls: 0,
        };
        let mut ids = IdStack::new();
        let mut places = PlaceStack::new();
        let pending = |cursor| Pending {
            place: Place { frame: 2, expr: 8 },
            cursor,
        };
        assert!(matches!(ids.try_push(&mut host, 7), Err(Stop::Refused)));
        assert!(matches!(
            places.try_push(&mut host, pending(13)),
            Err(Stop::Refused)
        ));
        assert!(ids.is_empty() && places.is_empty());

        host.remaining = 2;
        assert!(ids.try_push(&mut host, 7).is_ok());
        assert!(places.try_push(&mut host, pending(13)).is_ok());
        assert!(matches!(ids.try_push(&mut host, 9), Err(Stop::Refused)));
        assert!(matches!(
            places.try_push(&mut host, pending(17)),
            Err(Stop::Refused)
        ));
        assert_eq!(ids.pop(), 7);
        let saved = places.pop();
        assert_eq!(
            (saved.place.frame, saved.place.expr, saved.cursor),
            (2, 8, 13)
        );
        assert!(ids.try_push(&mut host, 9).is_ok());
        assert!(places.try_push(&mut host, pending(17)).is_ok());
        assert_eq!(ids.pop(), 9);
        assert_eq!(places.pop().cursor, 17);
        assert!(ids.is_empty() && places.is_empty());
        assert_eq!(host.calls, 6);
    }

    #[test]
    fn spare_and_zero_sized_slots_need_no_allocation() {
        let mut host = RefuseAfter {
            remaining: 0,
            calls: 0,
        };
        let mut values = Vec::with_capacity(2);
        values.push(6u32);
        assert!(matches!(storage::append(&mut host, &mut values, 8), Ok(1)));
        assert_eq!(values, [6, 8]);
        let mut empty = Vec::new();
        assert!(matches!(storage::append(&mut host, &mut empty, ()), Ok(0)));
        assert_eq!(empty.len(), 1);
        assert_eq!(host.calls, 0);
    }

    #[test]
    fn impossible_indices_and_layouts_stop_before_allocation() {
        let mut host = RefuseAfter {
            remaining: 0,
            calls: 0,
        };
        let mut cells = vec![14u64];
        assert!(matches!(
            storage::reserve_index(&mut host, &mut cells, usize::MAX),
            Err(Stop::Index)
        ));
        for count in [isize::MAX as usize / 8 + 1, usize::MAX] {
            assert!(matches!(
                storage::reserve(&mut host, &mut cells, count),
                Err(Stop::Layout)
            ));
        }
        assert_eq!(host.calls, 0);
        assert_eq!(cells, [14]);
    }

    #[test]
    fn request_growth_is_atomic_at_both_refusals_and_preserves_the_first_value() {
        for limit in 0..=1 {
            let mut host = RefuseAfter {
                remaining: limit,
                calls: 0,
            };
            let mut request = Request::new();
            assert!(matches!(
                request.try_supply(&mut host, 7, 2),
                Err(Stop::Refused)
            ));
            assert_eq!(host.calls, limit + 1);
            assert!(request.entries.is_empty());
            assert!(request.first.is_empty());
            assert_eq!(request.lookup(7), None);
            assert!(request.try_supply(&mut Allocation::Growing, 7, 2).is_ok());
            assert!(request.try_supply(&mut Allocation::Growing, 7, 5).is_ok());
            assert_eq!(request.entries, [(7, 2), (7, 5)]);
            assert_eq!(request.lookup(7), Some(2));
        }
    }
}
