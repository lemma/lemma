//! The same tax rule constructed directly in the verified IR.
use lemma_engine::core::{
    annotations::{AnnNode, Annotations, MemberAnn},
    eval::{
        self,
        cells::{num_of, path_of_prefix},
        context::{Ctx, Prepared},
        heap::{Heap, Seg},
        outcome::Outcome,
        request::{ReqVal, Request},
    },
    math::{
        naturals::small,
        rationals::{from_i64, ratio, small_integer},
    },
    plan::{try_missing_list_fallback, try_plan},
    program::{Definition, Exprs, Member, Node, Program},
    syntax::{Elem, Op, Ty},
};

fn main() {
    let mut exprs = Exprs::new();
    let given = exprs.intern(Node::Given(0, None));
    let income = exprs.intern(Node::Name(0));
    let rate = exprs.intern(Node::Number(ratio(false, small(4), small(5))));
    let net = exprs.intern(Node::Prim(Op::Mul, vec![income, rate]));
    let members = [given, net]
        .into_iter()
        .enumerate()
        .map(|(label, expr)| Member {
            label,
            about: label,
            row_arguments: Vec::new(),
            ty: Ty::Elem(Elem::Number),
            expr,
        })
        .collect();
    let program = Program {
        root: 0,
        exprs,
        definitions: vec![Definition {
            members,
            key: vec![],
            tables: vec![],
        }],
        measures: vec![],
    };
    let nodes = [(0, vec![]), (1, vec![]), (0, vec![]), (2, vec![1, 2])]
        .into_iter()
        .map(|(rank, parts)| AnnNode {
            rank,
            parts,
            layer: 0,
        })
        .collect();
    let members = [0, 3]
        .into_iter()
        .enumerate()
        .map(|(label, root)| MemberAnn {
            definition: 0,
            label,
            root,
        })
        .collect();
    let annotations = Annotations {
        nodes,
        members,
        sizes: vec![],
        unit_ranks: vec![],
    };
    let host = &mut lemma_engine::core::allocator();
    assert!(matches!(try_plan(&program, &annotations, host), Ok(Ok(()))));
    assert!(matches!(
        try_missing_list_fallback(&program, &annotations, host),
        Ok(None)
    ));
    let Ok(prepared) = Prepared::try_new(program, annotations, host) else {
        panic!("no room to prepare tax rules")
    };
    for (income, expected) in [(100, 80), (50, 40), (100, 80)] {
        let mut heap = Heap::new();
        let key = path_of_prefix(&mut heap, &[Seg::Label(0)], 1);
        let mut request = Request::new();
        let value = request.add(ReqVal::Num(from_i64(income)));
        request.supply(key, value);
        let ctx = Ctx::new(&prepared, &request);
        assert!(eval::intake(ctx, &mut heap));
        let Ok((memo, roots)) = eval::eval_with_roots(ctx, &mut heap) else {
            panic!("no room to evaluate tax rules")
        };
        let Outcome::Val(id) = memo.entries[memo.index_of(roots[1]).unwrap()].outcome else {
            panic!("net income")
        };
        let result = small_integer(&num_of(&heap, id).unwrap()).unwrap();
        assert_eq!(result, expected);
        println!("{result}");
    }
}
