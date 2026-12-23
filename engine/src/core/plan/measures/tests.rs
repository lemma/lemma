use super::*;
use crate::ir::program::Definition;
use crate::ir::syntax::{same_dimension, Elem};
use crate::plan::typing::fixtures::*;

#[test]
fn dimensions() {
    let mut p = base();
    p.measures.push(MeasureDecl::Derived(vec![(2, 2), (0, 1)]));
    assert!(same_dimension(&dim(&p, 0).unwrap(), &[(0, 1)]));
    assert!(same_dimension(&dim(&p, 2).unwrap(), &[(0, 1), (1, -1)]));
    assert!(same_dimension(&dim(&p, 3).unwrap(), &[(0, 3), (1, -2)]));
    assert!(dim(&p, 9).unwrap().is_empty());
    let combined = comb_dim(&p, &[(3, 1), (0, -3), (1, 2)]).unwrap();
    assert!(combined.is_empty());
}

#[test]
fn cyclic_measures_have_the_dimension_the_fuel_gives() {
    let mut p = base();
    p.measures = vec![
        MeasureDecl::Derived(vec![(1, 1)]),
        MeasureDecl::Derived(vec![(0, 1)]),
    ];
    assert!(dim(&p, 0).unwrap().is_empty());
    assert!(!measure_ok(&p, 0));
    assert!(!measure_ok(&p, 1));
    p.measures = vec![MeasureDecl::Derived(vec![(0, 1)])];
    assert!(!measure_ok(&p, 0));
}

#[test]
fn exponents_beyond_a_machine_word() {
    let mut p = base();
    p.measures = vec![MeasureDecl::Own];
    let mut i = 0;
    while i < 8 {
        let last = p.measures.len() - 1;
        p.measures
            .push(MeasureDecl::Derived(vec![(last, i64::MAX)]));
        i += 1;
    }
    assert!(dim(&p, 8).is_none());
    assert!(!dim_wide(&p, 8).is_empty());
    assert!(!measure_ok(&p, 8));
    p.measures
        .push(MeasureDecl::Derived(vec![(8, 1), (7, -i64::MAX)]));
    assert!(!measure_ok(&p, 9));
}

#[test]
fn exponents_within_1024() {
    let mut p = base();
    p.measures = vec![
        MeasureDecl::Own,
        MeasureDecl::Derived(vec![(0, 1024)]),
        MeasureDecl::Derived(vec![(0, 1025)]),
        MeasureDecl::Derived(vec![(0, -1024)]),
        MeasureDecl::Derived(vec![(0, -1025)]),
        MeasureDecl::Derived(vec![(0, 32)]),
        MeasureDecl::Derived(vec![(5, 32)]),
        MeasureDecl::Derived(vec![(6, 1), (0, 1)]),
    ];
    assert!(measure_ok(&p, 1));
    assert!(!measure_ok(&p, 2));
    assert!(measure_ok(&p, 3));
    assert!(!measure_ok(&p, 4));
    assert!(measure_ok(&p, 5));
    assert!(measure_ok(&p, 6));
    assert!(!measure_ok(&p, 7));
    assert!(dim(&p, 6).unwrap().iter().all(|e| e.1 == 1024));
}

#[test]
fn derived_measures() {
    let mut p = base();
    assert!(measure_ok(&p, 2));
    p.measures.push(MeasureDecl::Derived(vec![(0, 1), (0, -1)]));
    assert!(!measure_ok(&p, 3));
    p.measures.push(MeasureDecl::Derived(vec![(5, 1)]));
    assert!(!measure_ok(&p, 4));
    p.measures.push(MeasureDecl::Derived(vec![(0, 0)]));
    assert!(!measure_ok(&p, 5));
    assert!(measure_ok(&p, 99));
}

fn linked_program(first: i64, second: i64, same_name: bool) -> Program {
    let mut p = base();
    let a = number(&mut p, first);
    let b = number(&mut p, second);
    let mut d0 = definition(vec![]);
    d0.tables.push(table(0, vec![(1, a)]));
    let mut d1 = definition(vec![]);
    d1.tables
        .push(table(0, vec![(if same_name { 1 } else { 2 }, b)]));
    p.definitions.push(d0);
    p.definitions.push(d1);
    p
}

#[test]
fn tables_of_a_measure_are_linked() {
    assert!(measure_ok(&linked_program(1, 1, true), 0));
    assert!(!measure_ok(&linked_program(1, 2, true), 0));
    assert!(!measure_ok(&linked_program(1, 1, false), 0));
    let mut p = base();
    let g = given(&mut p, 0);
    let mut d = definition(vec![]);
    d.tables.push(table(0, vec![(1, g)]));
    p.definitions.push(d);
    assert!(!measure_ok(&p, 0));
    assert!(measure_ok(&p, 1));
}

#[test]
fn shapes() {
    let mut p = base();
    let a = number(&mut p, 1);
    p.definitions.push(definition(vec![
        member(0, Ty::Elem(Elem::Number), 0, a),
        member(1, Ty::Elem(Elem::Text), 1, a),
    ]));
    assert!(shape_ok(&crate::eval::context::member_table(&p), &p, 0));
    assert!(shape_ok(&crate::eval::context::member_table(&p), &p, 9));
    p.definitions[0].key = vec![0, 1];
    assert!(shape_ok(&crate::eval::context::member_table(&p), &p, 0));
    p.definitions[0].key = vec![0, 0];
    assert!(!shape_ok(&crate::eval::context::member_table(&p), &p, 0));
    p.definitions[0].key = vec![4];
    assert!(!shape_ok(&crate::eval::context::member_table(&p), &p, 0));
    p.definitions[0].members[1].label = 0;
    p.definitions[0].key = vec![];
    assert!(!shape_ok(&crate::eval::context::member_table(&p), &p, 0));
    p.definitions[0].members[1].label = 1;
    p.definitions[0].members[1].ty = Ty::Elem(Elem::Inst(vec![0]));
    p.definitions[0].key = vec![1];
    assert!(!shape_ok(&crate::eval::context::member_table(&p), &p, 0));
    p.definitions[0].members[1].ty = Ty::Elem(Elem::Range(RangeOf::Number));
    p.definitions[0].key = vec![1, 0];
    assert!(shape_ok(&crate::eval::context::member_table(&p), &p, 0));
    p.definitions[0].members[0].ty = Ty::Elem(Elem::Inst(vec![0]));
    assert!(!shape_ok(&crate::eval::context::member_table(&p), &p, 0));
    p.definitions[0].members[0].ty = Ty::Elem(Elem::Number);
    p.definitions[0].key = vec![0, 1];
    assert!(shape_ok(&crate::eval::context::member_table(&p), &p, 0));
    p.definitions[0].members[0].ty = Ty::Elem(Elem::Range(RangeOf::Number));
    assert!(shape_ok(&crate::eval::context::member_table(&p), &p, 0));
    let mut q = base();
    let one = number(&mut q, 1);
    let mut d = definition(vec![]);
    d.tables.push(table(7, vec![]));
    q.definitions.push(d);
    assert!(!shape_ok(&crate::eval::context::member_table(&q), &q, 0));
    let mut e = definition(vec![]);
    e.tables.push(table(0, vec![(1, one), (1, one)]));
    q.definitions[0] = e;
    assert!(!shape_ok(&crate::eval::context::member_table(&q), &q, 0));
    let mut f: Definition = definition(vec![]);
    f.tables.push(table(0, vec![]));
    f.tables.push(table(0, vec![]));
    q.definitions[0] = f;
    assert!(!shape_ok(&crate::eval::context::member_table(&q), &q, 0));
}

use crate::ir::syntax::{RangeOf, Ty};

#[test]
fn holder_and_connectivity_buffers_stop_at_the_first_refusal() {
    use crate::plan::tests::Reservations;

    for (second, linked) in [(1, true), (2, false)] {
        let p = linked_program(1, second, true);
        let requests = [1, 2, 2];
        for grants in 0..=requests.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let decision = try_measure_ok(&mut host, &p, 0);
            assert_eq!(host.sizes, requests[..(grants + 1).min(requests.len())]);
            if grants < requests.len() {
                assert!(matches!(decision, Err(Stop::Refused)));
            } else {
                assert_eq!(decision.unwrap(), linked);
            }
        }
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 0,
        };
        assert!(try_measure_ok(&mut host, &p, 1).unwrap());
        assert!(host.sizes.is_empty());
    }
}

#[test]
fn measure_walk_stops_on_a_root_cycle_only_when_no_dimension_is_required() {
    use crate::plan::tests::Reservations;

    let mut p = base();
    p.measures = vec![
        MeasureDecl::Derived(vec![(1, 1), (1, -2)]),
        MeasureDecl::Derived(vec![(0, 1), (2, 1)]),
        MeasureDecl::Own,
    ];
    for (complete, ids) in [(false, vec![0, 1]), (true, vec![0, 1, 2])] {
        let requests: Vec<_> = (1..=ids.len()).collect();
        for grants in 0..=ids.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let walk = reachable_measures(&mut host, &p, 0, complete);
            assert_eq!(host.sizes, requests[..(grants + 1).min(ids.len())]);
            if grants < ids.len() {
                assert!(matches!(walk, Err(Stop::Refused)));
            } else {
                assert_eq!(walk.unwrap(), (ids.clone(), true));
            }
        }
    }

    p.measures[1] = MeasureDecl::Derived(vec![(1, 1), (2, 1), (3, 1)]);
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 3,
    };
    assert_eq!(
        reachable_measures(&mut host, &p, 0, false).unwrap(),
        (vec![0, 1, 2], false)
    );
    assert_eq!(host.sizes, [1, 2, 3]);
}

fn four_dimension_rounds() -> (Program, Vec<usize>) {
    let mut p = base();
    p.measures = vec![
        MeasureDecl::Own,
        MeasureDecl::Derived(vec![(0, 3)]),
        MeasureDecl::Derived(vec![(1, 2)]),
        MeasureDecl::Derived(vec![(2, 1), (0, -1)]),
    ];
    // Discovery order is 3, 2, 0, 1. Each round sees only the preceding dimensions.
    let mut requests = vec![1, 2, 3, 4, 4, 4];
    let factor = &[2, 1][..];
    let own = &[2, 1, 1][..];
    let positive = &[2, 1, 2, 1, 2, 1, 1][..];
    let negative = &[2, 1, 2, 1, 1, 1][..];
    let difference = &[2, 1, 2, 1, 2, 1, 1, 1][..];
    for round in [
        [factor, factor, factor, own, factor],
        [factor, negative, factor, own, positive],
        [factor, negative, positive, own, positive],
        [positive, difference, positive, own, positive],
    ] {
        requests.extend(round.into_iter().flatten().copied());
    }
    (p, requests)
}

#[test]
fn size_type_checks_each_round_and_the_final_coefficient_after_prior_work() {
    use crate::ir::syntax::{same_ty, Meas};
    use crate::plan::premises::try_size_ty;
    use crate::plan::tests::Reservations;

    let (p, mut requests) = four_dimension_rounds();
    requests.insert(0, 1);
    requests.push(1);
    for grants in 1..=requests.len() {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants,
        };
        let prior = host.word(Vec::new(), 3).unwrap();
        let decision = try_size_ty(&mut host, &p, prior[0]);
        assert_eq!(host.sizes, requests[..(grants + 1).min(requests.len())]);
        if grants < requests.len() {
            assert!(matches!(decision, Err(Stop::Refused)));
        } else {
            let expected = Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, 5)])));
            assert!(same_ty(&decision.unwrap().unwrap(), &expected));
        }
    }
}

#[test]
fn cancelling_a_derived_dimension_needs_no_final_term_or_coefficient_storage() {
    use crate::plan::tests::Reservations;

    let (p, rounds) = four_dimension_rounds();
    let mut requests = vec![2, 1];
    requests.extend(rounds);
    requests.extend([2, 1, 2, 1, 1]);
    // The second factor cancels the first after the product is formed.
    requests.extend([2, 1, 2, 1, 1, 2, 1, 2, 1]);
    for grants in 0..=requests.len() {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants,
        };
        let result = try_comb_dim(&mut host, &p, &[(3, 1), (0, -5)]);
        assert_eq!(host.sizes, requests[..(grants + 1).min(requests.len())]);
        if grants < requests.len() {
            assert!(matches!(result, Err(Stop::Refused)));
        } else {
            assert_eq!(result.unwrap(), Some(Vec::new()));
        }
    }
}

#[test]
fn derived_dimensions_reserve_two_tables_for_all_rounds() {
    use crate::plan::tests::Reservations;

    let (mut p, requests) = four_dimension_rounds();
    for grants in 0..=requests.len() {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants,
        };
        let decision = try_measure_ok(&mut host, &p, 3);
        assert_eq!(host.sizes, requests[..(grants + 1).min(requests.len())]);
        if grants < requests.len() {
            assert!(matches!(decision, Err(Stop::Refused)));
        } else {
            assert!(decision.unwrap());
        }
    }
    assert_eq!(dim(&p, 3).unwrap(), [(0, 5)]);

    p.measures[1] = MeasureDecl::Derived(vec![(3, 1)]);
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 4,
    };
    assert!(!try_measure_ok(&mut host, &p, 3).unwrap());
    assert_eq!(host.sizes, [1, 2, 3, 4]);
}
