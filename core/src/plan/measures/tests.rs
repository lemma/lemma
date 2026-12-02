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
    assert!(shape_ok(&p, 0));
    assert!(shape_ok(&p, 9));
    p.definitions[0].key = vec![0, 1];
    assert!(shape_ok(&p, 0));
    p.definitions[0].key = vec![0, 0];
    assert!(!shape_ok(&p, 0));
    p.definitions[0].key = vec![4];
    assert!(!shape_ok(&p, 0));
    p.definitions[0].members[1].label = 0;
    p.definitions[0].key = vec![];
    assert!(!shape_ok(&p, 0));
    p.definitions[0].members[1].label = 1;
    p.definitions[0].members[1].ty = Ty::Elem(Elem::Inst(vec![0]));
    p.definitions[0].key = vec![1];
    assert!(!shape_ok(&p, 0));
    p.definitions[0].members[1].ty = Ty::Elem(Elem::Range(RangeOf::Number));
    p.definitions[0].key = vec![1, 0];
    assert!(!shape_ok(&p, 0));
    p.definitions[0].key = vec![0, 1];
    assert!(shape_ok(&p, 0));
    let mut q = base();
    let one = number(&mut q, 1);
    let mut d = definition(vec![]);
    d.tables.push(table(7, vec![]));
    q.definitions.push(d);
    assert!(!shape_ok(&q, 0));
    let mut e = definition(vec![]);
    e.tables.push(table(0, vec![(1, one), (1, one)]));
    q.definitions[0] = e;
    assert!(!shape_ok(&q, 0));
    let mut f: Definition = definition(vec![]);
    f.tables.push(table(0, vec![]));
    f.tables.push(table(0, vec![]));
    q.definitions[0] = f;
    assert!(!shape_ok(&q, 0));
}

use crate::ir::syntax::{RangeOf, Ty};
