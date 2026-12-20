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
    fn preparation_stops_at_the_first_refused_buffer() {
        use super::super::tests::taxes;
        use crate::verified::eval::context::Prepared;
        use crate::verified::plan::{try_missing_list_fallback, try_plan};

        // Exact growth for six root walks. Each writes to the definition's
        // output and uses a separate stack, reusing slots after each pop.
        let output = 5 + 4 + 4;
        let stacks = 2 + 3 + 3;
        let applications = 1;
        // Only the second application has arguments. All three definitions have members.
        let labels = 1 + 1;
        let openness = 1 + 3;
        // Both applications leave the root. One mark and one verdict per definition.
        let graph = 1 + 2;
        // Reuse the marks and queue for every start, including the cycle check.
        let sealing = 2 + 2;
        let spots = 1;
        let member_index = 2;
        let plan = 3
            + 1
            + 3
            + output
            + stacks
            + applications
            + labels
            + openness
            + graph
            + sealing
            + spots
            + member_index;
        let lists = plan + 3;
        let preparation = lists + 3;
        for remaining in 0..=preparation {
            let artifact = taxes();
            let program = artifact.program;
            let annotations = artifact.annotations;
            let mut host = RefuseAfter {
                remaining,
                calls: 0,
            };
            let verdict = try_plan(&program, &annotations, &mut host);
            assert_eq!(host.calls, (remaining + 1).min(plan));
            if remaining < plan {
                assert!(matches!(verdict, Err(Stop::Refused)));
                continue;
            }
            assert!(matches!(verdict, Ok(Ok(()))));
            let missing = try_missing_list_fallback(&program, &annotations, &mut host);
            assert_eq!(host.calls, (remaining + 1).min(lists));
            if remaining < lists {
                assert!(matches!(missing, Err(Stop::Refused)));
                continue;
            }
            assert!(matches!(missing, Ok(None)));
            let prepared = Prepared::try_new(program, annotations, &mut host);
            assert_eq!(host.calls, (remaining + 1).min(preparation));
            if remaining < preparation {
                assert!(matches!(prepared, Err(Stop::Refused)));
            } else {
                assert!(prepared.is_ok());
            }
        }
    }

    #[test]
    fn root_and_nested_stack_refusals_return_no_partial_answer() {
        use super::super::tests::{earned, taxes};
        use crate::verified::eval::{self, context::Ctx, outcome::same_place, outcome::Outcome};

        let plan = taxes().load().expect("admitted tax program");
        for remaining in [0, 1] {
            let (mut heap, request) = earned(100).finish().unwrap();
            let ctx = Ctx::new(&plan.prepared, &request);
            assert!(eval::intake(ctx, &heap));
            let host = RefuseAfter {
                remaining,
                calls: 0,
            };
            assert!(matches!(
                eval::try_eval_with_roots(ctx, &mut heap, host),
                Err(Stop::Refused)
            ));
        }

        for input in [|| earned(100), super::super::Input::default] {
            let (mut heap, request) = input().finish().unwrap();
            let ctx = Ctx::new(&plan.prepared, &request);
            assert!(eval::intake(ctx, &heap));
            let (mut reference, _) = input().finish().unwrap();
            assert!(eval::intake(ctx, &reference));
            let (expected, roots) = eval::eval_with_roots(ctx, &mut reference).unwrap();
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
    fn a_total_run_preserves_root_explanations_for_values_and_violations() {
        use super::super::tests::{earned, taxes};
        use crate::verified::eval::{self, context::Ctx, outcome::same_place, outcome::Outcome};

        let plan = taxes().load().expect("admitted tax program");
        for input in [|| earned(100), super::super::Input::default] {
            let (mut heap, request) = input().finish().unwrap();
            let ctx = Ctx::new(&plan.prepared, &request);
            assert!(eval::intake(ctx, &heap));
            let Ok((ordinary, roots)) =
                eval::try_eval_with_roots(ctx, &mut heap, Allocation::Growing)
            else {
                panic!("unexpected allocation refusal");
            };
            let (mut initial, _) = input().finish().unwrap();
            assert!(eval::intake(ctx, &initial));
            let total = eval::total(ctx, &mut initial).unwrap();
            assert!(!roots.is_empty());
            for root in roots {
                let before = eval::explain(ctx, &mut heap, &ordinary, root).unwrap();
                let after = eval::explain(ctx, &mut initial, &total, root).unwrap();
                assert!(!before.is_empty());
                assert_eq!(before.len(), after.len());
                for (a, b) in before.into_iter().zip(after) {
                    assert!(same_place(a.place, b.place));
                    match (a.outcome, b.outcome) {
                        (Outcome::Val(x), Outcome::Val(y))
                        | (Outcome::Violation(x), Outcome::Violation(y)) => assert_eq!(x, y),
                        _ => panic!("a total run changed the outcome"),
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
