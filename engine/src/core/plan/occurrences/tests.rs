use super::*;
use crate::ir::annotations::{AnnNode, MemberAnn};
use crate::ir::syntax::{Direction, Elem, Ty};
use crate::plan::member_ann;
use crate::plan::typing::fixtures::*;

fn node(parts: Vec<usize>) -> AnnNode {
    AnnNode {
        rank: 0,
        layer: 0,
        parts,
    }
}

#[test]
fn occurrences_follow_the_trees_and_mark_the_bodies() {
    let mut p = base();
    let xs = p.exprs.intern(Node::Name(1));
    let b = p.exprs.intern(Node::Binder(0));
    let one = number(&mut p, 1);
    let sum = p
        .exprs
        .intern(Node::Prim(crate::ir::syntax::Op::Add, vec![b, one]));
    let map = p.exprs.intern(Node::Map(xs, sum));
    let top = p.exprs.intern(Node::Sort(map, one, Direction::Asc));
    p.definitions
        .push(definition(vec![member(0, Ty::List(Elem::Number), 0, top)]));
    // the trees: xs, b, one, sum(b, one), map(xs, sum), one, sort(map, one)
    let a = Annotations {
        nodes: vec![
            node(vec![]),
            node(vec![]),
            node(vec![]),
            node(vec![1, 2]),
            node(vec![0, 3]),
            node(vec![]),
            node(vec![4, 5]),
        ],
        members: vec![MemberAnn {
            definition: 0,
            label: 0,
            root: 6,
        }],
        sizes: vec![],
        unit_ranks: vec![],
    };
    let occ = occurrences(&p, &a, top, member_ann(&a, 0, 0));
    let seen: Vec<(usize, bool)> = occ.iter().map(|o| (o.expr, o.in_body)).collect();
    assert_eq!(
        seen,
        vec![
            (top, false),
            (map, false),
            (xs, false),
            (sum, true),
            (b, true),
            (one, true),
            (one, true),
        ]
    );
}

#[test]
fn a_missing_tree_cuts_the_walk() {
    let mut p = base();
    let one = number(&mut p, 1);
    let two = number(&mut p, 2);
    let sum = p
        .exprs
        .intern(Node::Prim(crate::ir::syntax::Op::Add, vec![one, two]));
    p.definitions
        .push(definition(vec![member(0, Ty::Elem(Elem::Number), 0, sum)]));
    let a = Annotations {
        nodes: vec![],
        members: vec![],
        sizes: vec![],
        unit_ranks: vec![],
    };
    let occ = occurrences(&p, &a, sum, member_ann(&a, 0, 0));
    assert_eq!(occ.len(), 1);
}

#[test]
fn applications_are_listed_by_definition() {
    let mut p = base();
    let g = given(&mut p, 0);
    p.definitions
        .push(definition(vec![member(0, Ty::Elem(Elem::Number), 0, g)]));
    let one = number(&mut p, 1);
    let call = p.exprs.intern(Node::Apply(0, 3, vec![argument(0, one)]));
    p.definitions.push(definition(vec![member(
        0,
        Ty::Elem(Elem::Inst(vec![0])),
        0,
        call,
    )]));
    let a = Annotations {
        nodes: vec![node(vec![]), node(vec![0])],
        members: vec![MemberAnn {
            definition: 1,
            label: 0,
            root: 1,
        }],
        sizes: vec![],
        unit_ranks: vec![],
    };
    let apps = applications(&p, &a);
    assert_eq!(apps.len(), 1);
    assert_eq!(
        (apps[0].definition, apps[0].applied, apps[0].expr),
        (1, 0, call)
    );
    assert_eq!(argument_labels(&p, &apps[0]), vec![0]);
}

#[test]
fn roots_use_the_first_annotation_of_each_scoped_label() {
    let mut p = base();
    let one = number(&mut p, 1);
    let members = [7, 9, 7]
        .into_iter()
        .map(|label| member(label, Ty::Elem(Elem::Number), 0, one))
        .collect();
    p.definitions.push(definition(members));
    let a = Annotations {
        nodes: vec![node(vec![]), node(vec![]), node(vec![])],
        members: [(1, 7), (0, 7), (0, 7)]
            .into_iter()
            .enumerate()
            .map(|(root, (definition, label))| MemberAnn {
                definition,
                label,
                root,
            })
            .collect(),
        sizes: vec![],
        unit_ranks: vec![],
    };
    let roots = roots_of(&p, &a, 0);
    assert_eq!(roots.len(), 3);
    assert!(matches!(roots[0].ann, AnnRef::Node(1)));
    assert!(matches!(roots[1].ann, AnnRef::Default));
    assert!(matches!(roots[2].ann, AnnRef::Node(1)));
}

#[test]
fn equal_occurrences_use_the_capacity_of_their_own_buffer() {
    use std::cell::RefCell;

    struct Full {
        observed: RefCell<Vec<(bool, usize, usize)>>,
    }

    impl Storage for Full {
        fn layout<T, const STACK: bool>(&self, values: &mut Vec<T>) -> (usize, usize) {
            self.observed
                .borrow_mut()
                .push((STACK, values.len(), values.capacity()));
            (values.capacity(), size_of::<T>())
        }

        fn grow<T>(&mut self, values: &mut Vec<T>, count: usize) -> bool {
            assert_eq!(values.len(), values.capacity());
            assert_eq!(count, values.len() + 1);
            false
        }
    }

    let (program, annotations) = crate::plan::tests::base();
    let sum = program.definitions[0].members[1].expr;
    let ann = member_ann(&annotations, 0, 1);
    let root = Occurrence {
        expr: sum,
        ann,
        in_body: false,
    };
    let one = child_at(&program.exprs.nodes[sum], &annotations, root, 2, 1)
        .expect("the second operand of the sum is one");
    let mut out = Vec::with_capacity(2);
    out.push(one);
    let mut host = Full {
        observed: RefCell::new(Vec::new()),
    };
    // The pop leaves a slot for one. The name then needs a new stack slot.
    let result = walk_stack(&program, &annotations, &mut out, &mut host, vec![root]);
    assert!(matches!(result, Err(Stop::Refused)));
    assert_eq!(host.observed.into_inner(), [(false, 1, 2), (true, 1, 1)]);
    assert_eq!(out.len(), 2);
    assert_eq!(out[0].expr, one.expr);
    assert_eq!(out[1].expr, sum);
}

#[test]
fn shared_walk_keeps_duplicate_members_and_rows_in_declaration_order() {
    let mut p = base();
    let one = number(&mut p, 1);
    let two = number(&mut p, 2);
    let sum = p
        .exprs
        .intern(Node::Prim(crate::ir::syntax::Op::Add, vec![one, two]));
    let mut owner = definition(vec![
        member(0, Ty::Elem(Elem::Number), 0, sum),
        member(0, Ty::Elem(Elem::Number), 0, two),
    ]);
    owner.tables = vec![
        table(0, vec![(3, one), (3, two)]),
        table(1, vec![]),
        table(2, vec![(4, sum)]),
    ];
    p.definitions.push(owner);
    let a = Annotations {
        nodes: vec![node(vec![]), node(vec![0, 0])],
        members: vec![MemberAnn {
            definition: 0,
            label: 0,
            root: 1,
        }],
        sizes: vec![],
        unit_ranks: vec![],
    };
    let walk =
        indexed_occurrences(&p, &a, 0, &member_ann_table(&a), Vec::new(), &mut Direct).unwrap();
    let ids = |slice: &[Occurrence]| slice.iter().map(|o| o.expr).collect::<Vec<_>>();
    assert_eq!(ids(walk.at(0)), [sum, one, two]);
    assert_eq!(ids(walk.at(1)), [two]);
    let definition = &p.definitions[0];
    assert_eq!(ids(walk.row(definition, 0, 0)), [one]);
    assert_eq!(ids(walk.row(definition, 0, 1)), [two]);
    assert_eq!(ids(walk.row(definition, 2, 0)), [sum]);
}

#[test]
fn application_names_count_occurrences_within_each_definition() {
    let mut p = base();
    let first = p.exprs.intern(Node::Apply(0, 7, vec![]));
    let second = p.exprs.intern(Node::Apply(0, 8, vec![]));
    let make = |expressions: &[usize]| {
        definition(
            expressions
                .iter()
                .enumerate()
                .map(|(i, e)| member(i, Ty::Elem(Elem::Inst(vec![0])), 0, *e))
                .collect(),
        )
    };
    p.definitions.push(make(&[]));
    p.definitions.push(make(&[first]));
    p.definitions.push(make(&[first, second]));
    p.definitions.push(make(&[first, second, first]));
    let a = Annotations {
        nodes: vec![],
        members: vec![],
        sizes: vec![],
        unit_ranks: vec![],
    };
    let walks = all_occurrences(&p, &a);
    assert_eq!(
        walks
            .iter()
            .map(|w| (w.count, w.distinct))
            .collect::<Vec<_>>(),
        [(0, true), (1, true), (2, true), (3, false)]
    );
    assert_eq!(application_count(&p, &walks), 6);
}
