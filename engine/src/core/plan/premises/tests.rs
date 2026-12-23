use super::*;
use crate::ir::annotations::{AnnNode, MemberAnn};
use crate::ir::program::Definition;
use crate::plan::typing::fixtures::*;

fn none() -> Annotations {
    Annotations {
        nodes: Vec::new(),
        members: Vec::new(),
        sizes: Vec::new(),
        unit_ranks: Vec::new(),
    }
}

#[test]
fn a_member_has_its_type() {
    let mut p = base();
    let g = given(&mut p, 0);
    let one = number(&mut p, 1);
    let a = p.exprs.intern(Node::Name(0));
    let twice = p.exprs.intern(Node::Prim(Op::Add, vec![a, a]));
    p.definitions.push(definition(vec![
        member(0, Ty::Elem(Elem::Number), 0, g),
        member(1, Ty::Elem(Elem::Number), 0, twice),
        member(2, Ty::Elem(Elem::Text), 2, one),
        member(3, Ty::Elem(Elem::Number), 9, one),
        member(4, Ty::Elem(Elem::Number), 4, g),
    ]));
    let ann = none();
    assert!(member_ok(&p, &ann, 0, 0));
    assert!(member_ok(&p, &ann, 0, 1));
    assert!(!member_ok(&p, &ann, 0, 2));
    assert!(!member_ok(&p, &ann, 0, 3));
    // a `given` names the label of its member
    assert!(!member_ok(&p, &ann, 0, 4));
}

#[test]
fn a_given_is_the_whole_expression() {
    let mut p = base();
    let g = given(&mut p, 0);
    let sum = p.exprs.intern(Node::Prim(Op::Add, vec![g, g]));
    p.definitions
        .push(definition(vec![member(0, Ty::Elem(Elem::Number), 0, sum)]));
    let ann = Annotations {
        nodes: vec![
            AnnNode {
                rank: 0,
                layer: 0,
                parts: vec![],
            },
            AnnNode {
                rank: 0,
                layer: 0,
                parts: vec![0, 0],
            },
        ],
        members: vec![MemberAnn {
            definition: 0,
            label: 0,
            root: 1,
        }],
        sizes: Vec::new(),
        unit_ranks: Vec::new(),
    };
    assert!(!member_ok(&p, &ann, 0, 0));
    // with no tree for the expression the walk stops at its root
    assert!(member_ok(&p, &none(), 0, 0));
}

/// Definition 0 is the root and applies definition 1, which has an instance of definition 2
/// that nothing binds unless the application does.
fn instance_program(bind: bool, rows: bool) -> Program {
    let mut p = base();
    let g = given(&mut p, 0);
    let g1 = given(&mut p, 1);
    let rows_member = given(&mut p, 5);
    let call_args = if bind { vec![argument(0, g)] } else { vec![] };
    let _ = g;
    let me = p.exprs.intern(Node::SelfInstance);
    let call = p.exprs.intern(Node::Apply(1, 0, call_args));
    p.definitions.push(definition(vec![member(
        0,
        Ty::Elem(Elem::Inst(vec![1])),
        0,
        call,
    )]));
    let mut one = vec![member(0, Ty::Elem(Elem::Inst(vec![2])), 0, g1)];
    let _ = me;
    if rows {
        one.push(member(5, Ty::List(Elem::Inst(vec![2])), 5, rows_member));
    }
    p.definitions.push(definition(one));
    let n = given(&mut p, 0);
    p.definitions
        .push(definition(vec![member(0, Ty::Elem(Elem::Number), 0, n)]));
    p
}

#[test]
fn an_instance_with_no_fallback_is_bound_by_every_application() {
    let ann = Annotations {
        nodes: vec![
            AnnNode {
                rank: 0,
                layer: 0,
                parts: vec![],
            },
            AnnNode {
                rank: 0,
                layer: 0,
                parts: vec![0],
            },
        ],
        members: vec![MemberAnn {
            definition: 0,
            label: 0,
            root: 1,
        }],
        sizes: Vec::new(),
        unit_ranks: Vec::new(),
    };
    let mut p = instance_program(false, false);
    // the application in definition 0 does not bind the instance of definition 1
    assert!(!member_ok(&p, &ann, 1, 0));
    p = instance_program(true, false);
    // it binds the member 0 of definition 1 with an expression of the wrong type
    assert!(!member_ok(&p, &ann, 0, 0));
}

#[test]
fn what_the_request_makes() {
    let ann = none();
    let p = instance_program(false, true);
    let facts = Facts::new(&p, &ann);
    assert!(facts.request_makes(&p, 0));
    assert!(!facts.request_makes(&p, 1));
    // the application of definition 1 in the root binds no member, so its rows are open, and
    // a request gives the rows that are instances of definition 2
    assert!(facts.is_open(&p, 1, 5));
    assert!(!facts.is_open(&p, 0, 5));
    assert!(facts.request_makes(&p, 2));
}

#[test]
fn rows_of_a_request() {
    let mut p = base();
    let rows = given(&mut p, 0);
    let n = given(&mut p, 0);
    p.definitions.push(definition(vec![member(
        0,
        Ty::List(Elem::Inst(vec![1])),
        0,
        rows,
    )]));
    p.definitions
        .push(definition(vec![member(0, Ty::Elem(Elem::Number), 0, n)]));
    let ann = none();
    let facts = Facts::new(&p, &ann);
    assert!(facts.is_open(&p, 0, 0));
    assert!(facts.is_open(&p, 1, 0));
    assert!(facts.request_makes(&p, 1));
    assert!(!facts.request_rows(&p, 0));
    let _: Option<Definition> = None;
}

#[test]
fn a_unit_has_a_size() {
    let mut p = base();
    let two = number(&mut p, 2);
    let zero = number(&mut p, 0);
    let one = number(&mut p, 1);
    let me = p.exprs.intern(Node::SelfInstance);
    let factor = |measure: usize, exponent: i64| crate::ir::program::Factor {
        instance: me,
        measure,
        unit: 1,
        exponent,
    };
    let combo = p
        .exprs
        .intern(Node::Unit(vec![factor(1, -1), factor(0, 1)]));
    let wrong = p.exprs.intern(Node::Unit(vec![factor(0, 1)]));
    let scaled = p.exprs.intern(Node::Prim(Op::Mul, vec![two, combo]));
    let mut d = definition(vec![]);
    d.tables
        .push(table(0, vec![(1, one), (2, zero), (3, scaled)]));
    d.tables.push(table(1, vec![(1, one)]));
    d.tables.push(table(
        2,
        vec![(1, scaled), (2, combo), (3, wrong), (4, two)],
    ));
    p.definitions.push(d);
    let ann = none();
    assert!(size_ok(&p, &ann, 0, 0, 0));
    assert!(!size_ok(&p, &ann, 0, 0, 1));
    assert!(!size_ok(&p, &ann, 0, 0, 2));
    assert!(size_ok(&p, &ann, 0, 1, 0));
    assert!(size_ok(&p, &ann, 0, 2, 0));
    assert!(size_ok(&p, &ann, 0, 2, 1));
    assert!(!size_ok(&p, &ann, 0, 2, 2));
    assert!(!size_ok(&p, &ann, 0, 2, 3));
}

#[test]
fn size_matches_factor_multiplicities_directly_and_through_a_product() {
    let mut p = base();
    let one = number(&mut p, 1);
    let factor = |measure, exponent| Factor {
        instance: one,
        measure,
        unit: 0,
        exponent,
    };
    let unit = p
        .exprs
        .intern(Node::Unit(vec![factor(0, 1), factor(1, -2), factor(0, 1)]));
    let product = p.exprs.intern(Node::Prim(Op::Mul, vec![one, unit]));
    for index in [unit, product] {
        assert!(factor_size(&p, &[(1, -2), (0, 1), (0, 1)], index));
        assert!(!factor_size(&p, &[(1, -2), (1, -2), (0, 1)], index));
        assert!(!factor_size(&p, &[(0, 1), (1, -2)], index));
    }
    assert!(!factor_size(&p, &[], one));
}

#[test]
fn supplied_row_arguments_require_single_typed_given_targets_and_owner_names() {
    let mut p = base();
    let rate = given(&mut p, 0);
    let next = number(&mut p, 2);
    let children = given(&mut p, 2);
    let name = given(&mut p, 3);
    p.definitions.push(definition(vec![
        member(0, Ty::Elem(Elem::Number), 0, rate),
        member(1, Ty::Elem(Elem::Number), 1, next),
        member(2, Ty::List(Elem::Row(0)), 2, children),
        member(3, Ty::Elem(Elem::Text), 3, name),
    ]));
    p.definitions[0].members[2].row_arguments = vec![(0, 1)];
    assert!(member_ok(&p, &none(), 0, 2));
    for args in [
        vec![(0, 1), (0, 1)],
        vec![(1, 0)],
        vec![(0, 4)],
        vec![(4, 0)],
        vec![(3, 1)],
        vec![(2, 2)],
    ] {
        p.definitions[0].members[2].row_arguments = args;
        assert!(!member_ok(&p, &none(), 0, 2));
    }
    p.definitions[0].members[2].row_arguments = vec![(0, 1)];
    p.definitions[0].key.push(0);
    assert!(!member_ok(&p, &none(), 0, 2));
}
