use super::*;
use crate::ir::program::{Definition, Exprs, MeasureDecl, Member, Node, Program};
use crate::ir::syntax::Part;
use crate::math::naturals;
use crate::math::rationals;

fn program(measures: Vec<MeasureDecl>, definitions: usize) -> Program {
    let mut defs = Vec::new();
    for _ in 0..definitions {
        defs.push(Definition {
            members: Vec::new(),
            key: Vec::new(),
            tables: Vec::new(),
        });
    }
    Program {
        exprs: Exprs::new(),
        definitions: defs,
        measures,
        root: 0,
    }
}

fn amount(d: Vec<(usize, i64)>) -> Elem {
    Elem::Measure(Meas::Dimension(d))
}

#[test]
fn subtyping() {
    assert!(elem_sub(&Elem::Row(1), &Elem::Inst(vec![0, 1])));
    assert!(!elem_sub(&Elem::Row(2), &Elem::Inst(vec![0, 1])));
    assert!(elem_sub(&Elem::Inst(vec![1]), &Elem::Inst(vec![0, 1])));
    assert!(!elem_sub(&Elem::Inst(vec![0, 1]), &Elem::Inst(vec![1])));
    assert!(!elem_sub(&Elem::Inst(vec![0]), &Elem::Row(0)));
    assert!(ty_sub(
        &Ty::Keyed(vec![1], vec![KeyPart::Plain(Part::Text)]),
        &Ty::List(Elem::Inst(vec![1, 2]))
    ));
    assert!(!ty_sub(
        &Ty::Keyed(vec![1], vec![KeyPart::Plain(Part::Text)]),
        &Ty::List(Elem::Row(1))
    ));
    assert!(ty_sub(
        &Ty::Keyed(vec![1], vec![KeyPart::Plain(Part::Text)]),
        &Ty::Keyed(vec![1, 3], vec![KeyPart::Plain(Part::Text)])
    ));
    assert!(!ty_sub(
        &Ty::Keyed(vec![1], vec![KeyPart::Plain(Part::Text)]),
        &Ty::Keyed(vec![1, 3], vec![KeyPart::Plain(Part::Number)])
    ));
    assert!(!ty_sub(&Ty::List(Elem::Number), &Ty::Elem(Elem::Number)));
}

#[test]
fn well_formed() {
    let p = program(
        vec![MeasureDecl::Own, MeasureDecl::Derived(vec![(0, 1)])],
        2,
    );
    assert!(ty_wf(&p, 0, &Ty::Elem(amount(vec![(0, 1024)]))));
    assert!(!ty_wf(&p, 0, &Ty::Elem(amount(vec![(0, 1025)]))));
    assert!(!ty_wf(&p, 0, &Ty::Elem(amount(vec![(1, 1)]))));
    assert!(!ty_wf(&p, 0, &Ty::Elem(amount(Vec::new()))));
    assert!(ty_wf(&p, 0, &Ty::Elem(Elem::Row(0))));
    assert!(!ty_wf(&p, 0, &Ty::Elem(Elem::Row(1))));
    assert!(!ty_wf(&p, 0, &Ty::Elem(Elem::Inst(Vec::new()))));
    assert!(!ty_wf(&p, 0, &Ty::List(Elem::Inst(vec![2]))));
    let declared = Ty::Keyed(
        vec![0],
        vec![KeyPart::Plain(Part::Text), KeyPart::Range(Part::Number)],
    );
    // definition 0 declares no key yet
    assert!(!ty_wf(&p, 0, &declared));
    let mut p = p;
    let expr = p.exprs.intern(Node::Number(rationals::from_i64(1)));
    p.definitions[0].members.push(Member {
        row_arguments: Vec::new(),
        label: 0,
        ty: Ty::Elem(Elem::Text),
        about: 0,
        expr,
    });
    p.definitions[0].members.push(Member {
        row_arguments: Vec::new(),
        label: 1,
        ty: Ty::Elem(Elem::Range(RangeOf::Number)),
        about: 1,
        expr,
    });
    p.definitions[0].key = vec![0, 1];
    // a range of text is no key part
    let text_range = Ty::Keyed(vec![0], vec![KeyPart::Range(Part::Text)]);
    assert!(!ty_wf(&p, 0, &text_range));
    // the parts differ from those definition 0 declares
    let other_parts = Ty::Keyed(vec![0], vec![KeyPart::Plain(Part::Text)]);
    assert!(!ty_wf(&p, 0, &other_parts));
    // definition 1 declares no key
    let without_key = Ty::Keyed(
        vec![0, 1],
        vec![KeyPart::Plain(Part::Text), KeyPart::Range(Part::Number)],
    );
    assert!(!ty_wf(&p, 0, &without_key));
    let range_first = Ty::Keyed(
        vec![0],
        vec![KeyPart::Range(Part::Number), KeyPart::Plain(Part::Text)],
    );
    assert!(!ty_wf(&p, 0, &range_first));
    let range_last = Ty::Keyed(
        vec![0],
        vec![KeyPart::Plain(Part::Text), KeyPart::Range(Part::Number)],
    );
    assert!(ty_wf(&p, 0, &range_last));
    p.definitions[0].key.reverse();
    assert!(ty_wf(&p, 0, &range_first));
    assert!(!ty_wf(&p, 0, &range_last));
    p.definitions[0].members[0].ty = Ty::Elem(Elem::Range(RangeOf::Number));
    let both = Ty::Keyed(
        vec![0],
        vec![KeyPart::Range(Part::Number), KeyPart::Range(Part::Number)],
    );
    assert!(ty_wf(&p, 0, &both));
}

#[test]
fn arithmetic_types() {
    let money = amount(vec![(0, 1)]);
    let time = amount(vec![(1, 1)]);
    let ratio = Elem::Measure(Meas::Ratio);
    assert!(same_elem(
        &add_type(&money, &money, &mut Direct).unwrap().unwrap(),
        &money
    ));
    assert!(add_type(&money, &time, &mut Direct).unwrap().is_none());
    assert!(add_type(&ratio, &money, &mut Direct).unwrap().is_none());
    assert!(same_elem(
        &add_type(&Elem::Number, &amount(Vec::new()), &mut Direct)
            .unwrap()
            .unwrap(),
        &Elem::Number
    ));
    let per = div_type(&money, &time, &mut Direct).unwrap().unwrap();
    assert!(same_elem(&per, &amount(vec![(0, 1), (1, -1)])));
    assert!(same_elem(
        &div_type(&money, &money, &mut Direct).unwrap().unwrap(),
        &Elem::Number
    ));
    assert!(div_type(&ratio, &money, &mut Direct).unwrap().is_none());
    assert!(same_elem(
        &div_type(&ratio, &Elem::Number, &mut Direct)
            .unwrap()
            .unwrap(),
        &ratio
    ));
    assert!(same_elem(
        &mul_type(&money, &ratio, &mut Direct).unwrap().unwrap(),
        &money
    ));
    assert!(same_elem(
        &mul_type(&per, &time, &mut Direct).unwrap().unwrap(),
        &money
    ));
}

#[test]
fn power_types() {
    let money = amount(vec![(0, 2)]);
    let two = literal_of(&rationals::from_i64(2));
    let zero = literal_of(&rationals::from_i64(0));
    let half = literal_of(&rationals::ratio(
        false,
        naturals::from_u64(1),
        naturals::from_u64(2),
    ));
    assert!(same_elem(
        &pow_type(&money, &Elem::Number, &two, &mut Direct)
            .unwrap()
            .unwrap(),
        &amount(vec![(0, 4)])
    ));
    assert!(same_elem(
        &pow_type(&money, &Elem::Number, &zero, &mut Direct)
            .unwrap()
            .unwrap(),
        &Elem::Number
    ));
    assert!(pow_type(&money, &Elem::Number, &half, &mut Direct)
        .unwrap()
        .is_none());
    assert!(
        pow_type(&money, &Elem::Number, &Literal::NotLiteral, &mut Direct)
            .unwrap()
            .is_none()
    );
    assert!(same_elem(
        &pow_type(
            &Elem::Number,
            &Elem::Number,
            &Literal::NotLiteral,
            &mut Direct
        )
        .unwrap()
        .unwrap(),
        &Elem::Number
    ));
    let huge = literal_of(&rationals::whole(false, naturals::power_of_two(80)));
    assert!(pow_type(&money, &Elem::Number, &huge, &mut Direct)
        .unwrap()
        .is_none());
}

#[test]
fn primitive_types() {
    let money = amount(vec![(0, 1)]);
    let ratio = Elem::Measure(Meas::Ratio);
    let none = [Literal::NotLiteral, Literal::NotLiteral];
    let pair = [clone_elem(&money), clone_elem(&money)];
    assert!(matches!(op_type(Op::Lt, &pair, &none), Some(Elem::Boolean)));
    assert!(matches!(op_type(Op::Is, &pair, &none), Some(Elem::Boolean)));
    let texts = [Elem::Text, Elem::Text];
    assert!(op_type(Op::Lt, &texts, &none).is_none());
    assert!(matches!(
        op_type(Op::Is, &texts, &none),
        Some(Elem::Boolean)
    ));
    let one = [clone_elem(&money)];
    assert!(same_elem(&op_type(Op::Abs, &one, &none).unwrap(), &money));
    assert!(op_type(Op::Sqrt, &one, &none).is_none());
    assert!(matches!(
        op_type(Op::ToNumber, &[ratio], &none),
        Some(Elem::Number)
    ));
    assert!(op_type(Op::Round, &[], &none).is_none());
    assert!(same_elem(
        &op_type(Op::Round, &pair, &none).unwrap(),
        &money
    ));
}

#[test]
fn sets() {
    assert!(same_ids_vec(
        &union_sets(&[0, 2], &[1, 2, 3]),
        &[0, 1, 2, 3]
    ));
    assert!(is_subset(&[], &[1]));
}

fn same_ids_vec(a: &[usize], b: &[usize]) -> bool {
    crate::ir::syntax::same_ids(a, b)
}

#[test]
fn projecting_a_row_preserves_only_its_instance_supertypes() {
    for make in [Ty::Elem, Ty::List] {
        let row = make(Elem::Row(2));
        let containing = make(Elem::Inst(vec![1, 2]));
        assert!(ty_sub(&row, &row));
        assert!(!callee_sub(&row, &row));
        assert!(callee_sub(&row, &containing));
        assert!(!callee_sub(&row, &make(Elem::Inst(vec![1]))));
        assert!(callee_sub(&containing, &containing));
    }
}

#[test]
fn key_validation_compares_the_first_declaration_in_key_order() {
    let mut p = program(vec![], 1);
    let expr = p.exprs.intern(Node::Number(rationals::from_i64(3)));
    let def = &mut p.definitions[0];
    let price = || Meas::Dimension(vec![(0, 1), (2, -1)]);
    for (label, elem) in [
        (2, Elem::Range(RangeOf::Measure(price()))),
        (0, Elem::Measure(price())),
        (2, Elem::Number),
    ] {
        def.members.push(Member {
            row_arguments: Vec::new(),
            label,
            ty: Ty::Elem(elem),
            about: label,
            expr,
        });
    }
    def.key = vec![0, 2];
    let parts = [
        KeyPart::Plain(Part::Measure(price())),
        KeyPart::Range(Part::Measure(price())),
    ];
    assert!(declares_key(def, &parts));
    assert!(!declares_key(def, &parts[..1]));
    assert!(!declares_key(
        def,
        &[
            KeyPart::Plain(Part::Measure(price())),
            KeyPart::Plain(Part::Number)
        ]
    ));
    def.key.swap(0, 1);
    assert!(!declares_key(def, &parts));
    def.key = vec![0, 1];
    assert!(!declares_key(def, &parts));
    def.key.clear();
    assert!(!declares_key(def, &[]));
}

#[test]
fn arithmetic_reserves_dimensions_only_for_the_selected_operation() {
    use crate::plan::tests::Reservations;

    let money = || amount(vec![(0, 1)]);
    let time = || amount(vec![(1, 1)]);
    for (op, args, count, expected) in [
        (Op::Add, [money(), money()], 1, money()),
        (Op::Round, [money(), money()], 1, money()),
        (Op::Mul, [money(), time()], 2, amount(vec![(0, 1), (1, 1)])),
        (Op::Div, [money(), money()], 2, Elem::Number),
        (Op::Pow, [money(), Elem::Number], 1, amount(vec![(0, 2)])),
    ] {
        let literals = [Literal::NotLiteral, Literal::Whole(2)];
        for grants in 0..=1 {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let answer = try_op_type(op, &args, &literals, &mut host);
            assert_eq!(host.sizes, [count]);
            if grants == 0 {
                assert!(matches!(answer, Err(Stop::Refused)));
            } else {
                assert!(same_elem(&answer.unwrap().unwrap(), &expected));
            }
        }
    }
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 0,
    };
    assert!(matches!(add_type(&money(), &time(), &mut host), Ok(None)));
    assert!(matches!(
        mul_type(&Elem::Number, &Elem::Number, &mut host),
        Ok(Some(Elem::Number))
    ));
    assert!(host.sizes.is_empty());
}
