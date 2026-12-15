use super::*;
use crate::ir::annotations::{AnnNode, MemberAnn};
use crate::ir::syntax::{Direction, Elem, Ty};
use crate::plan::member_ann;
use crate::plan::typing::fixtures::*;

fn node(total: usize, parts: Vec<usize>) -> AnnNode {
    AnnNode {
        rank: 0,
        layer: 0,
        length: 0,
        total,
        parts,
    }
}

#[test]
fn a_body_has_the_total_of_its_operand_and_the_frames_of_its_scope_as_frames() {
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
            node(5, vec![]),
            node(0, vec![]),
            node(0, vec![]),
            node(0, vec![1, 2]),
            node(7, vec![0, 3]),
            node(0, vec![]),
            node(0, vec![4, 5]),
        ],
        members: vec![MemberAnn {
            definition: 0,
            label: 0,
            root: 6,
        }],
        sizes: vec![],
        unit_ranks: vec![],
    };
    let occ = occurrences(&p, &a, 2, top, member_ann(&a, 0, 0));
    let seen: Vec<(usize, u128, bool)> =
        occ.iter().map(|o| (o.expr, o.frames, o.in_body)).collect();
    assert_eq!(
        seen,
        vec![
            (top, 2, false),
            (map, 2, false),
            (xs, 2, false),
            (sum, 7, true),
            (b, 7, true),
            (one, 7, true),
            (one, 9, true),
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
    let occ = occurrences(&p, &a, 1, sum, member_ann(&a, 0, 0));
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
        nodes: vec![node(0, vec![]), node(0, vec![0])],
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
        nodes: vec![node(0, vec![]), node(0, vec![]), node(0, vec![])],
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
