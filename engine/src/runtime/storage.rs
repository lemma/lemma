//! Map checked allocation failures to request errors.
use super::RequestError;
pub(super) use crate::allocation::Allocation;
use crate::verified::eval::storage::Stop;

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
pub(super) mod tests {
    use super::*;
    use crate::verified::eval::{
        request::Request,
        storage::{self, Storage},
    };

    pub(in crate::runtime) struct RefuseAfter {
        pub(in crate::runtime) remaining: usize,
        pub(in crate::runtime) calls: usize,
    }

    impl Storage for RefuseAfter {
        fn layout<T, const STACK: bool>(&self, values: &mut Vec<T>) -> (usize, usize) {
            Allocation::Exact.layout::<T, STACK>(values)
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
    fn path_hits_and_retries_preserve_ids_when_cell_or_index_growth_is_refused() {
        use crate::verified::eval::heap::{Heap, Seg};

        for remaining in 0..=1 {
            let mut heap = Heap::try_new(&mut Allocation::Exact).unwrap();
            for parent in 0..7 {
                let id = heap
                    .try_path_push(parent, Seg::Label(parent + 1), &mut Allocation::Exact)
                    .unwrap();
                assert_eq!(id, parent + 1);
            }
            heap.cells = heap.cells.into_boxed_slice().into_vec();
            let slots = heap.index.slots.clone();
            let mut host = RefuseAfter {
                remaining,
                calls: 0,
            };
            assert_eq!(
                heap.try_path_push(0, Seg::Label(1), &mut host).ok(),
                Some(1)
            );
            assert_eq!(host.calls, 0);
            assert!(matches!(
                heap.try_path_push(7, Seg::Label(8), &mut host),
                Err(Stop::Refused)
            ));
            assert_eq!(host.calls, remaining + 1);
            assert_eq!(heap.cells.len(), 8);
            assert_eq!(heap.index.slots, slots);
            // The host reports the length, so the retry asks for the cell again.
            host.remaining = 2;
            assert_eq!(
                heap.try_path_push(7, Seg::Label(8), &mut host).ok(),
                Some(8)
            );
            assert_eq!(host.remaining, 0);
            assert_eq!(heap.index.slots.len(), 32);
            for parent in 0..8 {
                assert_eq!(
                    heap.try_path_push(parent, Seg::Label(parent + 1), &mut host)
                        .ok(),
                    Some(parent + 1)
                );
            }
            assert_eq!(host.calls, remaining + 3);
        }
    }

    #[test]
    fn root_storage_reserves_each_buffer_once_and_keeps_path_identifiers() {
        use crate::verified::eval::{
            cells,
            heap::{Heap, Seg},
        };

        for members in [0, 5, 6, 129] {
            let count = members + 3;
            let requests = if count > 8 { 3 } else { 2 };
            for remaining in 0..=requests {
                let mut heap = Heap::try_new(&mut Allocation::Exact).unwrap();
                let path = Seg::Label(40);
                assert_eq!(
                    heap.try_path_push(0, path, &mut Allocation::Exact).unwrap(),
                    1
                );
                heap.cells = heap.cells.into_boxed_slice().into_vec();
                let slots = heap.index.slots.clone();
                let mut host = RefuseAfter {
                    remaining,
                    calls: 0,
                };
                let result = heap.try_root_space(members, &mut host);
                assert_eq!(host.calls, (remaining + 1).min(requests));
                assert_eq!(heap.cells.len(), 2);
                assert!(heap.args.is_empty());
                assert_eq!(heap.try_path_push(0, path, &mut host).unwrap(), 1);
                if remaining < requests {
                    assert!(matches!(result, Err(Stop::Refused)));
                    assert_eq!(heap.index.slots, slots);
                    continue;
                }
                result.unwrap();
                assert_eq!(heap.index.slots, slots);
                let final_slots = 16.max((2 * count).next_power_of_two());
                assert!(heap.index.slots.capacity() >= final_slots);
                // The host reports the length, so a second reservation asks for each buffer again.
                host.remaining = requests;
                heap.try_root_space(members, &mut host).unwrap();
                assert_eq!(host.calls, 2 * requests);
                let backing = heap.index.slots.as_ptr();
                let capacities = (
                    heap.cells.capacity(),
                    heap.args.capacity(),
                    heap.index.slots.capacity(),
                );
                let root = cells::make_instance(&mut heap, 0, 0, vec![]);
                assert_eq!(root, 2);
                for label in 0..members {
                    assert_eq!(cells::make_frame(&mut heap, root, Some(label)), label + 3);
                }
                assert_eq!(heap.cells.len(), count);
                assert_eq!(heap.index.slots.len(), final_slots);
                assert_eq!(heap.index.slots.as_ptr(), backing);
                assert_eq!(
                    capacities,
                    (
                        heap.cells.capacity(),
                        heap.args.capacity(),
                        heap.index.slots.capacity()
                    )
                );
                assert_eq!(heap.try_path_push(0, path, &mut host).unwrap(), 1);
                assert_eq!(host.calls, 2 * requests);
            }
        }
    }

    #[test]
    fn root_and_frame_refusals_leave_the_previous_ids_reusable() {
        use crate::verified::eval::{
            cells,
            heap::{Heap, Seg},
        };

        for remaining in 0..=2 {
            let mut heap = Heap::try_new(&mut Allocation::Exact).unwrap();
            let mut host = RefuseAfter {
                remaining,
                calls: 0,
            };
            for parent in 0..7 {
                let path = heap
                    .try_path_push(parent, Seg::Position(parent + 1), &mut Allocation::Exact)
                    .unwrap();
                assert_eq!(path, parent + 1);
            }
            heap.cells = heap.cells.into_boxed_slice().into_vec();
            let slots = heap.index.slots.clone();
            assert!(matches!(heap.try_root(7, &mut host), Err(Stop::Refused)));
            assert_eq!(host.calls, remaining + 1);
            assert!(heap.args.is_empty());
            assert_eq!(heap.cells.len(), 8);
            assert_eq!(heap.index.slots, slots);
            // The host reports the length, so the retry asks for all three buffers again.
            host.remaining = 3;
            let root = heap.try_root(7, &mut host).unwrap();
            assert_eq!(root, 8);
            assert_eq!(heap.args.len(), 1);
            assert_eq!(heap.index.slots.len(), 32);
            assert_eq!(host.remaining, 0);
            assert_eq!(heap.try_root(7, &mut host).unwrap(), root);
            assert_eq!(host.calls, remaining + 4);
            heap.cells = heap.cells.into_boxed_slice().into_vec();
            assert!(matches!(
                heap.try_frame(root, Some(1), &mut host),
                Err(Stop::Refused)
            ));
            assert_eq!(heap.cells.len(), 9);
            host.remaining = 1;
            let frame = heap.try_frame(root, Some(1), &mut host).unwrap();
            assert_eq!(frame, 9);
            assert_eq!(cells::make_frame(&mut heap, root, Some(1)), frame);
            assert_eq!(heap.try_frame(root, Some(1), &mut host).unwrap(), frame);
            assert_eq!(cells::make_instance(&mut heap, 7, 0, vec![]), root);
            assert_eq!(host.calls, remaining + 6);
        }
    }

    #[test]
    fn size_interning_preserves_the_index_when_either_growth_is_refused() {
        use crate::verified::ir::program::{Exprs, Node};

        for remaining in 0..=2 {
            let mut exprs = Exprs::new();
            for name in 0..8 {
                assert_eq!(exprs.intern(Node::SizeOf(1, name)), name);
            }
            exprs.nodes = exprs.nodes.into_boxed_slice().into_vec();
            let mut host = RefuseAfter {
                remaining,
                calls: 0,
            };
            assert_eq!(
                exprs.try_intern(Node::SizeOf(1, 4), &mut host).ok(),
                Some(4)
            );
            assert_eq!(host.calls, 0);
            let result = exprs.try_intern(Node::SizeOf(1, 8), &mut host);
            assert_eq!(host.calls, (remaining + 1).min(2));
            if remaining < 2 {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(exprs.nodes.len(), 8);
                assert_eq!(exprs.slots.len(), 16);
                assert_eq!(exprs.find(&Node::SizeOf(1, 8)), None);
            } else {
                assert_eq!(result.ok(), Some(8));
                assert_eq!(exprs.nodes.len(), 9);
                assert_eq!(exprs.slots.len(), 32);
                assert_eq!(exprs.find(&Node::SizeOf(1, 8)), Some(8));
            }
            for name in 0..8 {
                assert_eq!(exprs.find(&Node::SizeOf(1, name)), Some(name));
            }
        }
    }

    #[test]
    fn application_names_keep_first_matches_across_refused_growth() {
        use crate::verified::eval::table::KeyTable;

        for remaining in 0..=2 {
            let mut table = KeyTable::new();
            let mut exact = Allocation::Exact;
            for name in 0..8 {
                assert_eq!(
                    table.try_insert((3, name, 0), name, &mut exact).ok(),
                    Some(true)
                );
            }
            let mut host = RefuseAfter {
                remaining,
                calls: 0,
            };
            assert_eq!(table.try_insert((3, 5, 0), 9, &mut host).ok(), Some(false));
            assert_eq!(host.calls, 0);
            let result = table.try_insert((3, 8, 0), 8, &mut host);
            assert_eq!(host.calls, (remaining + 1).min(2));
            if remaining < 2 {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(table.entries.len(), 8);
                assert_eq!(table.slots.len(), 16);
                assert_eq!(table.get((3, 8, 0)), None);
            } else {
                assert_eq!(result.ok(), Some(true));
                assert_eq!(table.slots.len(), 32);
                assert_eq!(table.get((3, 8, 0)), Some(8));
            }
            for name in 0..8 {
                assert_eq!(table.get((3, name, 0)), Some(name));
            }
        }
    }

    #[test]
    fn list_validation_reserves_declarations_only_for_a_missing_fallback() {
        use super::super::tests::{payroll, STAFF};
        use crate::verified::plan::try_missing_list_fallback;

        // The fallback-free list needs a name index, visit marks and one stack slot.
        let search = 1 + 1 + 1;
        for (fallback, allocations) in [(true, 3), (false, 9 + search)] {
            let artifact = payroll(fallback);
            for remaining in 0..=allocations {
                let mut host = RefuseAfter {
                    remaining,
                    calls: 0,
                };
                let result =
                    try_missing_list_fallback(&artifact.program, &artifact.annotations, &mut host);
                assert_eq!(host.calls, (remaining + 1).min(allocations));
                if remaining < allocations {
                    assert!(matches!(result, Err(Stop::Refused)));
                } else {
                    assert_eq!(result.ok(), Some((!fallback).then_some((0, STAFF))));
                }
            }
        }
    }

    #[test]
    fn list_validation_checks_every_site_buffer_before_reporting_a_row() {
        use super::super::tests::payroll;
        use crate::verified::ir::syntax::{Elem, Ty};
        use crate::verified::plan::try_missing_list_fallback;

        let mut artifact = payroll(true);
        let row = &mut artifact.program.definitions[1].members[0];
        row.ty = Ty::List(Elem::Number);
        let label = row.label;
        let indexes_and_search = 9 + 3;
        // Counts reused by the queue, headers, one nonempty row, marks.
        let allocations = indexes_and_search + 4;
        for remaining in 0..=allocations {
            let mut host = RefuseAfter {
                remaining,
                calls: 0,
            };
            let result =
                try_missing_list_fallback(&artifact.program, &artifact.annotations, &mut host);
            assert_eq!(host.calls, (remaining + 1).min(allocations));
            if remaining < allocations {
                assert!(matches!(result, Err(Stop::Refused)));
            } else {
                assert_eq!(result.ok(), Some(Some((1, label))));
            }
        }
    }

    #[test]
    fn artifact_validation_stops_at_the_first_refused_buffer() {
        use super::super::{representation, tests::taxes, LoadError};

        let mut host = RefuseAfter {
            remaining: usize::MAX,
            calls: 0,
        };
        let mut artifact = taxes();
        let sizes = representation::validate(&mut host, &mut artifact).unwrap();
        assert_eq!(sizes.len(), artifact.program.exprs.nodes.len());
        assert!(host.calls >= sizes.len() + 2);
        for remaining in 0..host.calls {
            let mut denied = RefuseAfter {
                remaining,
                calls: 0,
            };
            assert!(matches!(
                representation::validate(&mut denied, &mut taxes()),
                Err(LoadError::Room(Stop::Refused))
            ));
            assert_eq!(denied.calls, remaining + 1);
        }
    }

    #[test]
    fn admission_stops_on_refusal_even_when_delivering_diagnostics() {
        use super::super::{tests::taxes, LoadError};

        for rejected in [false, true] {
            let artifact = || {
                let mut a = taxes();
                if rejected {
                    a.annotations.nodes[6].rank = 0;
                }
                a
            };
            let mut host = RefuseAfter {
                remaining: usize::MAX,
                calls: 0,
            };
            let result = artifact().admit_with(&mut host);
            if rejected {
                let Err(LoadError::Rejected(reports)) = result else {
                    panic!("expected a ranking diagnostic")
                };
                assert!(!reports.is_empty());
            } else {
                result.unwrap();
            }
            assert!(host.calls > 0);
            for remaining in 0..host.calls {
                let mut denied = RefuseAfter {
                    remaining,
                    calls: 0,
                };
                assert!(matches!(
                    artifact().admit_with(&mut denied),
                    Err(LoadError::Room(Stop::Refused))
                ));
                assert_eq!(denied.calls, remaining + 1);
            }
        }
    }

    struct Varying {
        requests: Vec<(usize, usize, usize)>,
        refuse: usize,
    }

    impl Storage for Varying {
        fn layout<T, const STACK: bool>(&self, values: &mut Vec<T>) -> (usize, usize) {
            Allocation::Growing.layout::<T, STACK>(values)
        }

        fn grow<T>(&mut self, values: &mut Vec<T>, count: usize) -> bool {
            // The reported count is the length, also where an earlier grant left spare room.
            assert!(count > values.len());
            self.requests.push((size_of::<T>(), values.len(), count));
            if self.requests.len() == self.refuse {
                return false;
            }
            let spare = self.requests.len() % 4;
            values
                .try_reserve_exact(count - values.len() + spare)
                .is_ok()
        }
    }

    #[test]
    fn loading_replays_every_refusal_across_admission_and_preparation() {
        use super::super::{
            tests::{payroll, taxes},
            Artifact, LoadError, Rows,
        };

        fn check(build: impl Fn() -> Artifact) {
            let mut host = Varying {
                requests: Vec::new(),
                refuse: usize::MAX,
            };
            let mut artifact = build().admit_with(&mut host).unwrap().into_artifact();
            let after_admission = host.requests.len();
            let prepared = crate::verified::eval::context::Prepared::try_new(
                artifact.program,
                artifact.annotations,
                &mut host,
            )
            .unwrap();
            assert!(after_admission > 0 && after_admission < host.requests.len());
            Rows::new(&prepared.program, &artifact.sources, &mut host).unwrap();
            artifact.sources.take_bases(&mut host).unwrap();
            for refuse in 1..=host.requests.len() {
                let mut denied = Varying {
                    requests: Vec::new(),
                    refuse,
                };
                assert!(matches!(
                    build().load_with(&mut denied),
                    Err(LoadError::Room(Stop::Refused))
                ));
                assert_eq!(denied.requests, host.requests[..refuse]);
            }
            let mut granted = Varying {
                requests: Vec::new(),
                refuse: host.requests.len() + 1,
            };
            build().load_with(&mut granted).unwrap();
            assert_eq!(granted.requests, host.requests);
        }
        check(taxes);
        check(|| payroll(true));

        #[cfg(feature = "compiler")]
        {
            use crate::compiler::{compile, ResourceLimits, Selection};
            check(|| {
                compile(
                    "orders.lemma",
                    r#"spec item
data sku: text
data price: number
spec order
uses item
data items: item list
 -> add sku: "paint", price: 4
 -> add sku: "brush"
rule total: items -> sum price
spec invoice
uses order -> with items.2.price: 7
rule due: order.total"#,
                    Selection {
                        book: None,
                        name: "invoice",
                        instant: 0,
                    },
                    &ResourceLimits::representation(),
                )
                .unwrap()
            });
        }
    }

    #[cfg(feature = "compiler")]
    #[test]
    fn constant_tables_stop_at_each_refusal_after_admission() {
        use super::super::{tests::payroll, LoadError};

        let mut granted = RefuseAfter {
            remaining: usize::MAX,
            calls: 0,
        };
        let admitted = payroll(true).admit_with(&mut granted).unwrap();
        let prior = granted.calls;
        admitted.validation_tables(&mut granted).unwrap();
        assert!(granted.calls > prior);
        for remaining in prior..granted.calls {
            let mut denied = RefuseAfter {
                remaining,
                calls: 0,
            };
            let admitted = payroll(true).admit_with(&mut denied).unwrap();
            assert_eq!(denied.calls, prior);
            assert!(matches!(
                admitted.validation_tables(&mut denied),
                Err(LoadError::Room(Stop::Refused))
            ));
            assert_eq!(denied.calls, remaining + 1);
        }
    }

    #[test]
    fn row_index_never_exposes_a_refused_entry() {
        use super::super::row_index::RowIndex;
        let mut complete = false;
        for remaining in 0..=64 {
            let mut index = RowIndex::default();
            let mut host = RefuseAfter {
                remaining,
                calls: 0,
            };
            for position in 1..=20 {
                let key = (3, position);
                if let Err(reason) = index.insert(&mut host, key, position) {
                    assert!(matches!(reason, Stop::Refused));
                    assert_eq!(index.get(&key), None);
                    assert_eq!(host.calls, remaining + 1);
                    break;
                }
                let used = host.calls;
                assert_eq!(
                    index.insert(&mut host, key, position * 2).unwrap(),
                    Some(position)
                );
                assert_eq!(used, host.calls);
            }
            for position in 1..=index.len() {
                assert_eq!(index.get(&(3, position)), Some(&(position * 2)));
            }
            if index.len() == 20 {
                complete = true;
                break;
            }
        }
        assert!(complete);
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
        // The two applications in the root definition need entries and hash slots.
        let application_names = 2;
        let applications = 1;
        // Only the second application has arguments. All three definitions have members.
        let labels = 1 + 1;
        let openness = 1 + 3;
        // Headers, the counting queue and one row for both root applications.
        let graph = 1 + 1 + 1;
        // Open flags, verdicts and marks. Traversals reuse the counting queue.
        let sealing = 3;
        let spots = 1;
        let member_index = 2;
        // Infer both projections, then the given and net expression in each tax definition.
        let inference = 13 + 18 + 2 * (5 + 14);
        // Scope resolution visits both projections and each tax definition independently.
        let resolution = 2 + 3 + 2 * (1 + 3);
        // Ranking borrows each root. The two projections enqueue their operands,
        // the second application enqueues its argument, and each product has two operands.
        let ranking = 1 + 2 + 2 * 2;
        let plan = 3
            + 1
            + 3
            + output
            + stacks
            + application_names
            + applications
            + labels
            + openness
            + graph
            + sealing
            + spots
            + member_index
            + inference
            + resolution
            + ranking;
        let lists = plan + 3;
        let empty_unit_indexes = 4;
        // Name index, visit marks, two stack slots, two names and two applications.
        let search = 1 + 1 + 2 + 2 + 2;
        let preparation = lists + 3 + member_index + empty_unit_indexes + search;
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
    fn intake_replays_each_refusal_through_shared_parents_and_row_boundaries() {
        use super::super::{tests::payroll, Input, Segment};
        use crate::verified::eval::{self, context::Ctx, request::ReqVal};
        use crate::verified::math::rationals::from_i64;

        let plan = payroll(true).load().unwrap();
        let staff = Segment::Member("staff".into());
        for rows in [19, 20] {
            let mut input = Input::default();
            let key = plan.key(std::slice::from_ref(&staff)).unwrap();
            input.supply(key, ReqVal::Rows(rows));
            for position in 1..=20 {
                let key = plan
                    .key(&[
                        staff.clone(),
                        Segment::Position(position),
                        Segment::Member("income".into()),
                    ])
                    .unwrap();
                input.supply(key, ReqVal::Num(from_i64(100)));
            }
            let (heap, request) = input.finish().unwrap();
            let ctx = Ctx::new(&plan.prepared, &request);
            let mut granted = Varying {
                requests: Vec::new(),
                refuse: usize::MAX,
            };
            assert_eq!(eval::intake(ctx, &heap), rows == 20);
            assert_eq!(
                eval::try_intake(ctx, &heap, &mut granted).ok(),
                Some(rows == 20)
            );
            let replacements: Vec<_> = granted
                .requests
                .iter()
                .filter(|&&(size, len, n)| size == size_of::<usize>() && len == 0 && n >= 16)
                .map(|&(_, _, n)| n)
                .collect();
            assert_eq!(replacements, [16, 32, 64]);
            for refuse in 1..=granted.requests.len() {
                let mut denied = Varying {
                    requests: Vec::new(),
                    refuse,
                };
                assert!(matches!(
                    eval::try_intake(ctx, &heap, &mut denied),
                    Err(Stop::Refused)
                ));
                assert_eq!(denied.requests, granted.requests[..refuse]);
            }
        }
    }

    #[test]
    fn intake_of_a_root_member_needs_no_path_storage() {
        use super::super::{tests::payroll, Input, Segment};
        use crate::verified::eval::{self, context::Ctx, request::ReqVal};

        let plan = payroll(true).load().unwrap();
        let mut input = Input::default();
        input.supply(
            plan.key(&[Segment::Member("staff".into())]).unwrap(),
            ReqVal::Rows(3),
        );
        let (heap, request) = input.finish().unwrap();
        let ctx = Ctx::new(&plan.prepared, &request);
        let mut denied = RefuseAfter {
            remaining: 0,
            calls: 0,
        };
        assert_eq!(eval::try_intake(ctx, &heap, &mut denied).ok(), Some(true));
        assert_eq!(denied.calls, 0);
    }

    fn every_refusal(run: impl Fn(&mut Varying) -> Result<(), RequestError>) {
        let mut granted = Varying {
            requests: Vec::new(),
            refuse: usize::MAX,
        };
        run(&mut granted).unwrap();
        assert!(!granted.requests.is_empty());
        for refuse in 1..=granted.requests.len() {
            let mut denied = Varying {
                requests: Vec::new(),
                refuse,
            };
            assert_eq!(run(&mut denied), Err(RequestError::AllocationRefused));
            assert_eq!(denied.requests, granted.requests[..refuse]);
        }
    }

    #[test]
    fn ordering_fractional_instants_checks_cross_products_before_copying_offsets() {
        use crate::runtime::Input;
        use crate::verified::{
            eval::request::ReqVal,
            math::{naturals, rationals},
        };
        every_refusal(|host| {
            let mut input = Input::default();
            for numerator in [3, 1] {
                let fraction = rationals::ratio(
                    false,
                    naturals::small(numerator),
                    naturals::power_of_two(130),
                );
                input.values.push(ReqVal::Amount(fraction, Vec::new()));
            }
            input.offsets.insert(0, 60);
            input.offsets.insert(1, -30);
            input.values.push(ReqVal::Range(0, 1));
            let ReqVal::List(offsets) = input.clock_offsets(2, host)? else {
                panic!("expected two ordered offsets")
            };
            assert_eq!(host.requests[0].0, size_of::<u32>());
            assert_eq!(offsets, [3, 4]);
            for (i, seconds) in [(3, -1800), (4, 3600)] {
                let ReqVal::Num(n) = &input.values[i] else {
                    panic!("expected seconds")
                };
                assert_eq!(rationals::small_integer(n), Some(seconds));
            }
            Ok(())
        });
    }

    #[test]
    fn selection_and_offset_lists_stop_before_the_first_denied_write() {
        use crate::runtime::{Input, END_OF_DATES};
        use crate::verified::{eval::request::ReqVal, math::rationals::small_integer};
        every_refusal(|host| {
            let mut input = Input::default();
            let last = END_OF_DATES - 1;
            input.supply_selection(10, last, host)?;
            assert_eq!(input.entries, [(1, 0)]);
            let ReqVal::Amount(n, fs) = &input.values[0] else {
                panic!("expected a date")
            };
            assert_eq!(small_integer(n), Some(i128::from(last)));
            assert_eq!(fs.len(), 1);
            assert_eq!(fs[0].path, 0);
            let earlier = input.instant(0);
            input.values.push(earlier);
            input.offsets.insert(0, 120);
            input.offsets.insert(1, -60);
            input.values.push(ReqVal::Range(0, 1));
            input.values.push(ReqVal::List(vec![0, 1, 0]));
            for (id, expected) in [(2, vec![-3600, 7200]), (3, vec![7200, -3600, 7200])] {
                let ReqVal::List(xs) = input.clock_offsets(id, host)? else {
                    panic!("expected clock offsets")
                };
                let seconds: Vec<i128> = xs
                    .iter()
                    .map(|&i| {
                        let ReqVal::Num(n) = &input.values[i] else {
                            panic!("expected seconds")
                        };
                        small_integer(n).unwrap()
                    })
                    .collect();
                assert_eq!(seconds, expected);
            }
            Ok(())
        });
    }

    #[cfg(feature = "compiler")]
    #[test]
    fn selected_family_reuses_the_root_buffer_and_keeps_the_host_through_replay() {
        use crate::runtime::{Input, Response, END_OF_DATES};
        use crate::verified::eval::{
            cells::num_of,
            outcome::{same_place, Outcome},
        };
        use crate::verified::math::rationals::small_integer;

        let plan = crate::compile_plan(
            "duty.lemma",
            "spec duty
rule due: 80
spec duty 2025
rule net: 100
rule rate: 2
rule premium: 5
rule tax: net * rate
rule due: tax + premium",
            crate::Selection {
                book: None,
                name: "duty",
                instant: 0,
            },
            &crate::ResourceLimits::representation(),
        )
        .unwrap();
        assert!(plan.rows.family.is_some());
        for (instant, expected, count) in [(0, 80, 1), (END_OF_DATES - 1, 205, 5)] {
            let label = plan.label_at(instant, "due").unwrap();
            every_refusal(|host| {
                let mut answer = Response::evaluate_on(&plan, instant, Input::default(), host)?;
                assert_eq!(answer.roots.len(), count);
                let root = answer.root(label).unwrap();
                let Some(Outcome::Val(value)) = answer.outcome(label) else {
                    panic!("expected a duty amount");
                };
                assert_eq!(
                    small_integer(&num_of(answer.heap(), value).unwrap()),
                    Some(expected)
                );
                let trace = answer.explain_on(root, host)?;
                let due = trace.last().unwrap();
                assert!(same_place(due.place, root));
                assert!(matches!(due.outcome, Outcome::Val(id) if id == value));
                Ok(())
            });
        }
    }

    #[cfg(feature = "compiler")]
    #[test]
    fn total_visits_resume_the_selected_family_and_publish_only_a_complete_memo() {
        use crate::runtime::{Input, Response, END_OF_DATES};
        use crate::verified::eval::{cells::num_of, outcome::Outcome};
        use crate::verified::math::rationals::small_integer;

        let plan = crate::compile_plan(
            "levy.lemma",
            "spec levy
rule due: 80
spec levy 2025
rule net: 100
rule rate: 2
rule due: net * rate",
            crate::Selection {
                book: None,
                name: "levy",
                instant: 0,
            },
            &crate::ResourceLimits::representation(),
        )
        .unwrap();
        for (instant, expected) in [(0, 80), (END_OF_DATES - 1, 200)] {
            let label = plan.label_at(instant, "due").unwrap();
            every_refusal(|host| {
                let mut answer = Response::evaluate_on(&plan, instant, Input::default(), host)?;
                let Some(Outcome::Val(id)) = answer.outcome(label) else {
                    panic!("BUG: a levy amount was expected");
                };
                let original = answer.memo.entries.len();
                let result = answer.ensure_total_on(host);
                if result.is_err() {
                    assert!(!answer.total);
                    assert_eq!(answer.memo.entries.len(), original);
                } else {
                    assert!(answer.total);
                    let requests = host.requests.len();
                    answer.ensure_total_on(host)?;
                    assert_eq!(host.requests.len(), requests);
                    let root = answer.root(label).unwrap();
                    let trace = answer.explain_on(root, host)?;
                    let due = trace.last().unwrap();
                    assert!(crate::verified::eval::outcome::same_place(due.place, root));
                    assert!(matches!(due.outcome, Outcome::Val(value) if value == id));
                    assert!(host.requests.len() > requests);
                }
                assert!(matches!(answer.outcome(label), Some(Outcome::Val(value)) if value == id));
                assert_eq!(
                    small_integer(&num_of(answer.heap(), id).unwrap()),
                    Some(expected)
                );
                result
            });
        }
    }

    #[cfg(feature = "compiler")]
    #[test]
    fn one_input_reaches_each_selected_version_or_stops_on_the_refused_buffer() {
        use crate::runtime::{Input, Segment, END_OF_DATES};
        use crate::verified::{eval::request::ReqVal, math::rationals::from_i64};
        let plan = crate::compile_plan(
            "duties.lemma",
            "spec duty 2023
data base: number
rule tax: base * 2
spec duty 2025
data base: number
rule tax: base * 3
spec declaration
data filed: date
uses fee: duty -> effective filed
rule due: fee.tax",
            crate::Selection {
                book: None,
                name: "declaration",
                instant: 0,
            },
            &crate::ResourceLimits::representation(),
        )
        .unwrap();
        let path = [
            Segment::Application("fee".into()),
            Segment::Member("base".into()),
        ];
        let keys = plan.keys(&path);
        assert_eq!(keys.len(), 2);
        every_refusal(|host| {
            let mut input = Input::default();
            let result = input.set_on(&plan, 0, "FEE.Base", ReqVal::Num(from_i64(40)), host);
            if result.is_err() {
                assert!(input.paths.is_empty());
                assert!(input.values.is_empty());
                assert!(input.entries.is_empty());
            }
            result?;
            assert_eq!(input.entries, [(0, 0)]);
            assert_eq!(input.paths[0].len(), keys[0].len());
            assert!(input.paths[0]
                .iter()
                .zip(&keys[0])
                .all(|(&x, &y)| crate::verified::eval::heap::same_seg(x, y)));
            Ok(())
        });
        every_refusal(|host| {
            let mut input = Input::default();
            input.paths.push(Vec::new());
            let parent = 0;
            let child = input.extend_path(parent, keys[0].clone());
            input.supply_at(child, ReqVal::Num(from_i64(40)));
            input.supply_instant(
                plan.key(&[Segment::Member("filed".into())]).unwrap(),
                END_OF_DATES - 1,
            );
            let response = super::super::Response::evaluate_on(&plan, 0, input, host)?;
            let delivered = response.keys(&path);
            assert_eq!(delivered.len(), keys.len());
            for (a, b) in delivered.iter().zip(&keys) {
                assert_eq!(a.len(), b.len());
                assert!(a
                    .iter()
                    .zip(b)
                    .all(|(&x, &y)| crate::verified::eval::heap::same_seg(x, y)));
            }
            let label = plan.label("due").unwrap();
            let Some(crate::verified::eval::outcome::Outcome::Val(id)) = response.outcome(label)
            else {
                panic!("expected the selected duty")
            };
            let n = crate::verified::eval::cells::num_of(response.heap(), id).unwrap();
            assert_eq!(
                crate::verified::math::rationals::small_integer(&n),
                Some(120)
            );
            Ok(())
        });
    }

    #[test]
    fn heap_initialization_and_evaluation_stop_at_the_first_denial() {
        use super::super::{
            tests::{earned, taxes},
            Response,
        };
        use crate::verified::eval::{
            heap::Cell,
            outcome::{Entry, Place},
        };

        let plan = taxes().load().unwrap();
        let selection = plan.sources.selection;
        let mut granted = Varying {
            requests: Vec::new(),
            refuse: usize::MAX,
        };
        let response = Response::evaluate_on(&plan, selection, earned(100), &mut granted).unwrap();
        let roots = response.roots.len();
        assert_eq!(roots, 2);
        let requests = granted.requests;
        assert_eq!(
            &requests[..3],
            &[
                (size_of::<Cell>(), 0, 1),
                (size_of::<usize>(), 0, 16),
                (size_of::<usize>(), 0, 16),
            ]
        );
        assert!(requests.windows(3).any(|s| s
            == [
                (size_of::<Place>(), 0, roots),
                (size_of::<Entry>(), 0, roots),
                (size_of::<usize>(), 0, 16),
            ]));
        for refuse in 1..=requests.len() {
            let mut denied = Varying {
                requests: Vec::new(),
                refuse,
            };
            assert!(matches!(
                Response::evaluate_on(&plan, selection, earned(100), &mut denied),
                Err(RequestError::AllocationRefused)
            ));
            assert_eq!(denied.requests, requests[..refuse]);
        }
    }

    #[test]
    fn typed_result_and_missing_source_stop_on_the_first_refused_copy() {
        use super::super::{
            tests::{earned, taxes},
            Input, Requirement, ResultValue, Value,
        };
        let plan = taxes().load().unwrap();
        every_refusal(|host| {
            let mut answer = plan.evaluate(Input::default())?;
            let Some(ResultValue::Violation(sources)) = answer.get_on("second_net", host)? else {
                panic!("expected missing income")
            };
            assert_eq!(sources.len(), 1);
            assert_eq!(sources[0].path, "first.income");
            assert_eq!(sources[0].requirement, Requirement::Present);
            let mut supplied = plan.evaluate(earned(1))?;
            let Some(ResultValue::Value(Value::Number(net))) =
                supplied.get_on("second_net", host)?
            else {
                panic!("expected the second tax result")
            };
            assert_eq!(net.numerator().limbs, [16]);
            assert_eq!(net.denominator().limbs, [25]);
            Ok(())
        });
    }

    #[test]
    fn nested_trace_retains_the_row_and_origin_through_each_storage_request() {
        use super::super::{
            tests::{payroll, STAFF},
            Input, Response, Segment,
        };
        use crate::verified::eval::{heap::Seg, request::ReqVal};
        let plan = std::sync::Arc::new(payroll(true).load().unwrap());
        let path = [
            Segment::Member("staff".into()),
            Segment::Position(2),
            Segment::Member("income".into()),
        ];
        every_refusal(|host| {
            let mut input = Input::default();
            input.supply(vec![Seg::Label(STAFF)], ReqVal::Rows(2));
            let mut answer =
                Response::evaluate_on(plan.clone(), plan.sources.selection, input, host)?;
            let before = host.requests.len();
            let trace = answer.trace_at_on(&path, host)?.unwrap();
            assert!(host.requests.len() > before);
            let result = trace.last().unwrap();
            assert_eq!(trace.instance(result), path[..2]);
            assert_eq!(result.origins.len(), 1);
            assert_eq!(result.origins[0].declaration, "income");
            assert!(result.positions.is_empty());
            Ok(())
        });
    }

    #[test]
    fn replay_continues_the_root_allocation_history_and_preserves_the_inspected_cause() {
        use super::super::{
            tests::{inspected_taxes, invalid_income},
            Input, Response,
        };
        use crate::verified::eval::{
            cells::is_bool_value,
            outcome::{same_place, Outcome},
        };

        let plan = inspected_taxes();
        let label = plan.label("rejected").unwrap();
        for (input, established) in [
            (Input::default as fn() -> Input, false),
            (invalid_income, true),
        ] {
            every_refusal(|host| {
                let mut answer =
                    Response::evaluate_on(&plan, plan.sources.selection, input(), host)?;
                let root = answer.root(label).unwrap();
                let before = host.requests.len();
                let trace = answer.explain_on(root, host)?;
                assert!(host.requests.len() > before);
                let inspection = trace.last().unwrap();
                assert!(same_place(inspection.place, root));
                let [operand] = inspection.reads.as_slice() else {
                    panic!("inspection reads exactly its operand");
                };
                let cause = trace
                    .iter()
                    .find(|e| same_place(e.place, *operand))
                    .unwrap();
                let Outcome::Violation(id) = cause.outcome else {
                    panic!("expected the income violation");
                };
                assert_eq!(answer.heap.sources_of(id).len(), 1);
                let start = host.requests.len();
                assert!(answer.violations_on(usize::MAX, host)?.is_none());
                assert_eq!(host.requests.len(), start);
                let sources = answer.violations_on(label, host)?.unwrap();
                assert_eq!(sources.len(), usize::from(!established));
                assert_eq!(host.requests.len() == start, established);
                match inspection.outcome {
                    Outcome::Val(value) => {
                        assert!(established);
                        assert!(is_bool_value(&answer.heap, value, true));
                    }
                    Outcome::Violation(pending) => {
                        assert!(!established);
                        assert_eq!(pending, id);
                    }
                }
                Ok(())
            });
        }
    }

    #[test]
    fn path_aliases_preserve_the_first_binding_and_stop_at_the_refused_growth() {
        use super::super::Input;
        use crate::verified::eval::{heap::Seg, request::ReqVal};

        for count in [32, 33] {
            every_refusal(|host| {
                let mut input = Input::default();
                input.paths.push(vec![Seg::Label(5)]);
                for row in 1..count - 1 {
                    let path = input.extend_path(0, vec![Seg::Position(row), Seg::Label(9)]);
                    input.supply_at(path, ReqVal::Bool(true));
                }
                input
                    .paths
                    .push(vec![Seg::Label(5), Seg::Position(1), Seg::Label(9)]);
                input.entries.push((count - 1, input.values.len()));
                match input.finish_on(host) {
                    Err(RequestError::DuplicateKey(i)) => assert_eq!(i, count - 1),
                    Err(other) => return Err(other),
                    Ok(_) => panic!("a second binding of the same key must be rejected"),
                }
                let scratch = (size_of::<usize>(), 0, count);
                assert_eq!(host.requests[0] == scratch, count > 32);
                Ok(())
            });
        }
    }

    #[test]
    fn query_keeps_the_hosts_history_through_total_and_both_graphs() {
        use super::super::{
            tests::{earned, key, taxes, FIRST, SECOND_NET},
            Input, Response,
        };

        let plan = taxes().load().unwrap();
        for supplied in [false, true] {
            every_refusal(|host| {
                let input = if supplied {
                    earned(100)
                } else {
                    Input::default()
                };
                let mut answer = Response::evaluate_on(&plan, plan.sources.selection, input, host)?;
                let root = answer.root(SECOND_NET).expect("second rule");
                let previous = host.requests.len();
                let (needed, known) = answer.query_place_on(root, host)?;
                assert!(answer.total);
                assert!(host.requests.len() > previous);
                assert_eq!(needed.spells(&key(FIRST)), !supplied);
                assert_eq!(known.spells(&key(FIRST)), supplied);
                Ok(())
            });
        }
    }

    #[test]
    fn mandatory_inputs_keep_the_hosts_history_through_total_and_accepting_rounds() {
        use super::super::{
            tests::{earned, taxes, SECOND_NET},
            RequiredKeys, Response, Segment,
        };
        use crate::verified::eval::cells::path_segments;

        let plan = taxes().load().unwrap();
        every_refusal(|host| {
            let mut answer =
                Response::evaluate_on(&plan, plan.sources.selection, earned(100), host)?;
            answer.ensure_total_on(host)?;
            let previous = host.requests.len();
            let Some(RequiredKeys::Keys(keys)) = answer.required_on(SECOND_NET, host)? else {
                panic!("BUG: the second net amount has a finite set of mandatory inputs");
            };
            assert!(host.requests.len() > previous);
            assert_eq!(keys.len(), 1);
            assert_eq!(
                plan.caller_path(&path_segments(answer.heap(), keys[0])),
                Some(vec![
                    Segment::Application("first".into()),
                    Segment::Member("income".into())
                ])
            );
            Ok(())
        });
    }

    #[test]
    fn unreferenced_input_paths_still_occupy_cells_before_the_first_root() {
        use super::super::{
            tests::{earned, taxes},
            Response,
        };
        use crate::verified::{
            eval::{cells, heap::Seg, outcome::Outcome, reads},
            math::rationals::small_integer,
        };

        let plan = taxes().load().unwrap();
        every_refusal(|host| {
            let mut input = earned(100);
            let extra = 130;
            for position in 1..=extra {
                input.paths.push(vec![Seg::Position(position)]);
            }
            let answer = Response::evaluate_on(&plan, plan.sources.selection, input, host)?;
            let first = cells::frame_instance(&answer.heap, answer.roots[0].frame);
            // Empty path, the application and its input, then the unused paths.
            assert_eq!(first, 3 + extra);
            let Some(Outcome::Val(value)) = reads::get(&answer.memo, answer.roots[1]) else {
                panic!("expected the second net amount");
            };
            let amount = cells::num_of(&answer.heap, value).expect("numeric result");
            assert_eq!(small_integer(&amount), Some(64));
            Ok(())
        });
    }

    #[test]
    fn direct_checked_evaluation_reserves_the_root_heap_before_interning() {
        use super::super::tests::{earned, taxes};
        use crate::verified::eval::{self, context::Ctx, heap::Cell};

        let plan = taxes().load().unwrap();
        every_refusal(|host| {
            let (mut heap, request) = earned(100).finish()?;
            let ctx = Ctx::new(&plan.prepared, &request);
            heap.cells = heap.cells.into_boxed_slice().into_vec();
            let before = heap.cells.len();
            let members = ctx.program.definitions[ctx.program.root].members.len();
            let result = eval::try_eval_with_roots(ctx, &mut heap, &mut *host);
            assert_eq!(
                host.requests[0],
                (size_of::<Cell>(), before, before + members + 1)
            );
            if host.refuse == 1 {
                assert_eq!(heap.cells.len(), before);
                assert!(heap.args.is_empty());
            }
            let (_, roots) = result?;
            assert_eq!(roots.len(), members);
            Ok(())
        });
    }

    #[test]
    fn refused_root_places_leave_the_input_heap_untouched() {
        use super::super::tests::{earned, taxes};
        use crate::verified::eval::{
            self,
            context::Ctx,
            heap::{Arg, Cell},
            outcome::Place,
        };

        let plan = taxes().load().unwrap();
        let (mut heap, request) = earned(100).finish().unwrap();
        let ctx = Ctx::new(&plan.prepared, &request);
        let members = ctx.program.definitions[ctx.program.root].members.len();
        heap.try_root_space(members, &mut Allocation::Growing)
            .unwrap();
        let cells = heap.cells.len();
        let slots = heap.index.slots.clone();
        // The host reports the length, so the evaluation asks for the root cells and the
        // argument header again before it asks for the root places.
        let mut host = Varying {
            requests: Vec::new(),
            refuse: 3,
        };
        assert!(matches!(
            eval::try_eval_with_roots(ctx, &mut heap, &mut host),
            Err(Stop::Refused)
        ));
        assert_eq!(
            host.requests,
            [
                (size_of::<Cell>(), cells, cells + members + 1),
                (size_of::<Vec<Arg>>(), 0, 1),
                (size_of::<Place>(), 0, 2),
            ]
        );
        assert_eq!(heap.cells.len(), cells);
        assert_eq!(heap.index.slots, slots);
        assert!(heap.args.is_empty());
    }

    #[test]
    fn root_and_nested_stack_refusals_return_no_partial_answer() {
        use super::super::tests::{earned, taxes};
        use crate::verified::eval::{self, context::Ctx, outcome::same_place, outcome::Outcome};

        let plan = taxes().load().expect("admitted tax program");
        // The root cells and the argument header again, since the host reports the length, then
        // the root places, memo entries and slots, the root frame and the request after it.
        for remaining in 0..=6 {
            let (mut heap, request) = earned(100).finish().unwrap();
            let ctx = Ctx::new(&plan.prepared, &request);
            assert!(eval::intake(ctx, &heap));
            let members = ctx.program.definitions[ctx.program.root].members.len();
            heap.try_root_space(members, &mut Allocation::Growing)
                .unwrap();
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

    fn assert_same_trace(
        before: &[crate::verified::eval::outcome::Explained],
        after: Vec<crate::verified::eval::outcome::Explained>,
    ) {
        use crate::verified::eval::outcome::{same_place, Outcome};
        assert!(!before.is_empty());
        assert_eq!(before.len(), after.len());
        for (a, b) in before.iter().zip(after) {
            assert!(same_place(a.place, b.place));
            match (a.outcome, b.outcome) {
                (Outcome::Val(x), Outcome::Val(y))
                | (Outcome::Violation(x), Outcome::Violation(y)) => assert_eq!(x, y),
                _ => panic!("evaluation changed the outcome"),
            }
            assert_eq!(a.reads.len(), b.reads.len());
            for (left, right) in a.reads.iter().copied().zip(b.reads) {
                assert!(same_place(left, right));
            }
        }
    }

    #[test]
    fn deferred_reads_share_the_memo_and_preserve_earlier_traces() {
        use super::super::tests::{earned, taxes};
        let plan = taxes().load().unwrap();
        let members = &plan.prepared.program.definitions[plan.prepared.program.root].members;
        let first = members[0].label;
        let second = members[1].label;
        for input in [|| earned(100), super::super::Input::default] {
            every_refusal(|host| {
                let mut answer = crate::runtime::Response::start(
                    &plan,
                    plan.sources.selection,
                    input(),
                    true,
                    host,
                )?;
                assert!(answer.memo.entries.is_empty());
                answer.read_on(first, host)?.expect("first net");
                assert!(answer.root(second).is_none());
                let place = answer.root(first).unwrap();
                let before = answer.explain_on(place, host)?;
                let count = answer.memo.entries.len();
                answer.read_on(second, host)?.expect("second net");
                assert!(answer.memo.entries.len() > count);
                let final_count = answer.memo.entries.len();
                answer.read_on(first, host)?.expect("retained net");
                assert_eq!(answer.memo.entries.len(), final_count);
                assert_same_trace(&before, answer.explain_on(place, host)?);
                answer.read_all_on(host)?;
                assert_eq!(answer.memo.entries.len(), final_count);
                assert_same_trace(&before, answer.explain_on(place, host)?);
                Ok(())
            });
        }
    }

    #[test]
    fn a_total_run_preserves_root_explanations_for_values_and_violations() {
        use super::super::tests::{earned, taxes};
        use crate::verified::eval::{self, context::Ctx};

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
            let mut baselines = Vec::new();
            for root in roots {
                let before = eval::explain(ctx, &mut heap, &ordinary, root).unwrap();
                let after = eval::explain(ctx, &mut initial, &total, root).unwrap();
                assert_same_trace(&before, after);
                baselines.push(before);
            }

            every_refusal(|host| {
                let mut answer = crate::runtime::Response::evaluate_on(
                    &plan,
                    plan.sources.selection,
                    input(),
                    host,
                )?;
                answer.ensure_total_on(host)?;
                assert_eq!(answer.roots.len(), baselines.len());
                for (i, baseline) in baselines.iter().enumerate() {
                    let root = answer.roots[i];
                    let replay = answer.explain_on(root, host)?;
                    assert_same_trace(baseline, replay);
                }
                Ok(())
            });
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
        // The host reports the length, so it is asked for each slot. The spare slot is granted
        // in the buffer the vector has.
        let mut host = RefuseAfter {
            remaining: 2,
            calls: 0,
        };
        let mut values = Vec::with_capacity(2);
        values.push(6u32);
        let buffer = (values.as_ptr(), values.capacity());
        assert!(matches!(storage::append(&mut host, &mut values, 8), Ok(1)));
        assert_eq!(values, [6, 8]);
        assert_eq!((values.as_ptr(), values.capacity()), buffer);
        let mut empty = Vec::new();
        assert!(matches!(storage::append(&mut host, &mut empty, ()), Ok(0)));
        assert_eq!(empty.len(), 1);
        assert_eq!(host.calls, 2);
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
