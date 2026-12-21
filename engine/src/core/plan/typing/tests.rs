use super::fixtures::*;
use super::*;
use crate::ir::program::{Argument, Branch, Factor, Node};
use crate::ir::syntax::{Direction, KeyPart, Meas, Op, Part};
use crate::math::rationals;
use crate::plan::types::clone_ty;

fn at(p: &Program, d: usize, binders: Vec<Ty>, e: usize) -> Option<Ty> {
    least_type(
        p,
        &Scope {
            definition: d,
            binders,
        },
        e,
    )
}

fn is(t: &Option<Ty>, want: &Ty) -> bool {
    match t {
        Some(x) => same_ty(x, want),
        None => false,
    }
}

/// Definition 0 has `a`, `b` money, `t` time (labels 0, 1, 2), all given, and `xs` (3) a
/// list of instances of definition 1, whose member 0 is a number.
fn two_definitions() -> Program {
    let mut p = base();
    let a = given(&mut p, 0);
    let b = given(&mut p, 1);
    let t = given(&mut p, 2);
    let xs = given(&mut p, 3);
    let n = given(&mut p, 0);
    p.definitions.push(definition(vec![
        member(0, Ty::Elem(money()), 0, a),
        member(1, Ty::Elem(money()), 1, b),
        member(2, Ty::Elem(time()), 2, t),
        member(3, Ty::List(Elem::Inst(vec![1])), 3, xs),
    ]));
    p.definitions
        .push(definition(vec![member(0, Ty::Elem(Elem::Number), 0, n)]));
    p
}

#[test]
fn literals_and_names() {
    let mut p = two_definitions();
    let one = number(&mut p, 1);
    let yes = p.exprs.intern(Node::Boolean(true));
    let a = p.exprs.intern(Node::Name(0));
    let nothing = p.exprs.intern(Node::Name(9));
    let me = p.exprs.intern(Node::SelfInstance);
    let size = p.exprs.intern(Node::SizeOf(0, 0));
    assert!(is(&at(&p, 0, vec![], one), &Ty::Elem(Elem::Number)));
    assert!(is(&at(&p, 0, vec![], yes), &Ty::Elem(Elem::Boolean)));
    assert!(is(&at(&p, 0, vec![], a), &Ty::Elem(money())));
    assert!(at(&p, 0, vec![], nothing).is_none());
    assert!(is(&at(&p, 1, vec![], me), &Ty::Elem(Elem::Inst(vec![1]))));
    assert!(at(&p, 5, vec![], me).is_none());
    assert!(at(&p, 0, vec![], size).is_none());
    let text = p.exprs.intern(Node::Text(vec![0xD800]));
    assert!(at(&p, 0, vec![], text).is_none());
    let text = p.exprs.intern(Node::Text(vec![0x41, 0x10FFFF]));
    assert!(is(&at(&p, 0, vec![], text), &Ty::Elem(Elem::Text)));
}

#[test]
fn subsumption() {
    let mut p = two_definitions();
    let xs = p.exprs.intern(Node::Name(3));
    let scope = Scope {
        definition: 0,
        binders: vec![],
    };
    assert!(typed_as(&p, &scope, xs, &Ty::List(Elem::Inst(vec![1]))));
    assert!(typed_as(&p, &scope, xs, &Ty::List(Elem::Inst(vec![0, 1]))));
    assert!(!typed_as(&p, &scope, xs, &Ty::List(Elem::Inst(vec![0]))));
    assert!(!typed_as(&p, &scope, xs, &Ty::List(Elem::Inst(vec![1, 7]))));
    assert!(!typed_as(&p, &scope, xs, &Ty::Elem(Elem::Number)));
}

#[test]
fn arithmetic() {
    let mut p = two_definitions();
    let a = p.exprs.intern(Node::Name(0));
    let b = p.exprs.intern(Node::Name(1));
    let t = p.exprs.intern(Node::Name(2));
    let sum = p.exprs.intern(Node::Prim(Op::Add, vec![a, b]));
    let bad = p.exprs.intern(Node::Prim(Op::Add, vec![a, t]));
    let rate = p.exprs.intern(Node::Prim(Op::Div, vec![a, t]));
    let two = number(&mut p, 2);
    let square = p.exprs.intern(Node::Prim(Op::Pow, vec![a, two]));
    let one_half = p.exprs.intern(Node::Number(rationals::ratio(
        false,
        crate::math::naturals::from_u64(1),
        crate::math::naturals::from_u64(2),
    )));
    let root = p.exprs.intern(Node::Prim(Op::Pow, vec![a, one_half]));
    let beyond = number(&mut p, 2000);
    let too_much = p.exprs.intern(Node::Prim(Op::Pow, vec![a, beyond]));
    assert!(is(&at(&p, 0, vec![], sum), &Ty::Elem(money())));
    assert!(at(&p, 0, vec![], bad).is_none());
    assert!(is(
        &at(&p, 0, vec![], rate),
        &Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, 1), (1, -1)])))
    ));
    assert!(is(
        &at(&p, 0, vec![], square),
        &Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, 2)])))
    ));
    assert!(at(&p, 0, vec![], root).is_none());
    assert!(at(&p, 0, vec![], too_much).is_none());
}

#[test]
fn project_and_apply() {
    let mut p = two_definitions();
    let xs = p.exprs.intern(Node::Name(3));
    let x = p.exprs.intern(Node::First(xs));
    let n = p
        .exprs
        .intern(Node::Project(x, 0, vec![1], Ty::Elem(Elem::Number)));
    let wrong = p
        .exprs
        .intern(Node::Project(x, 0, vec![1], Ty::Elem(money())));
    assert!(is(&at(&p, 0, vec![], x), &Ty::Elem(Elem::Inst(vec![1]))));
    assert!(is(&at(&p, 0, vec![], n), &Ty::Elem(Elem::Number)));
    assert!(at(&p, 0, vec![], wrong).is_none());
    let three = number(&mut p, 3);
    let call = p.exprs.intern(Node::Apply(
        1,
        0,
        vec![Argument {
            label: 0,
            expr: three,
        }],
    ));
    let unbound = p.exprs.intern(Node::Apply(
        1,
        0,
        vec![Argument {
            label: 4,
            expr: three,
        }],
    ));
    let text = p.exprs.intern(Node::Text(vec![65]));
    let ill = p.exprs.intern(Node::Apply(
        1,
        0,
        vec![Argument {
            label: 0,
            expr: text,
        }],
    ));
    assert!(is(&at(&p, 0, vec![], call), &Ty::Elem(Elem::Inst(vec![1]))));
    assert!(at(&p, 0, vec![], unbound).is_none());
    assert!(at(&p, 0, vec![], ill).is_none());
    let outside = p.exprs.intern(Node::Apply(7, 0, vec![]));
    assert!(at(&p, 0, vec![], outside).is_none());
}

#[test]
fn list_operators() {
    let mut p = two_definitions();
    let xs = p.exprs.intern(Node::Name(3));
    let b0 = p.exprs.intern(Node::Binder(0));
    let n = p
        .exprs
        .intern(Node::Project(b0, 0, vec![1], Ty::Elem(Elem::Number)));
    let one = number(&mut p, 1);
    let positive = p.exprs.intern(Node::Prim(Op::Lt, vec![one, n]));
    let map = p.exprs.intern(Node::Map(xs, n));
    let filter = p.exprs.intern(Node::Filter(xs, positive));
    let sort = p.exprs.intern(Node::Sort(xs, n, Direction::Asc));
    let find = p.exprs.intern(Node::Find(xs, positive));
    let any = p.exprs.intern(Node::Any(xs, positive));
    let sum = p.exprs.intern(Node::Sum(xs, n, Elem::Number));
    let sum_money = p.exprs.intern(Node::Sum(xs, n, money()));
    let product = p.exprs.intern(Node::Product(xs, n));
    let escaped = p.exprs.intern(Node::Map(xs, b0));
    let outside = p.exprs.intern(Node::Binder(0));
    assert!(is(&at(&p, 0, vec![], map), &Ty::List(Elem::Number)));
    assert!(is(
        &at(&p, 0, vec![], filter),
        &Ty::List(Elem::Inst(vec![1]))
    ));
    assert!(is(&at(&p, 0, vec![], sort), &Ty::List(Elem::Inst(vec![1]))));
    assert!(is(&at(&p, 0, vec![], find), &Ty::Elem(Elem::Inst(vec![1]))));
    assert!(is(&at(&p, 0, vec![], any), &Ty::Elem(Elem::Boolean)));
    assert!(is(&at(&p, 0, vec![], sum), &Ty::Elem(Elem::Number)));
    assert!(at(&p, 0, vec![], sum_money).is_none());
    assert!(is(&at(&p, 0, vec![], product), &Ty::Elem(Elem::Number)));
    assert!(is(
        &at(&p, 0, vec![], escaped),
        &Ty::List(Elem::Inst(vec![1]))
    ));
    assert!(at(&p, 0, vec![], outside).is_none());
    assert!(is(
        &at(&p, 0, vec![Ty::Elem(Elem::Text)], outside),
        &Ty::Elem(Elem::Text)
    ));
}

#[test]
fn append_joins_instances() {
    let mut p = two_definitions();
    let xs = p.exprs.intern(Node::Name(3));
    let empty0 = p.exprs.intern(Node::List(vec![], Elem::Inst(vec![0])));
    let empty1 = p.exprs.intern(Node::List(vec![], Elem::Inst(vec![1])));
    let numbers = p.exprs.intern(Node::List(vec![], Elem::Number));
    let join = p.exprs.intern(Node::Append(xs, empty0));
    let same = p.exprs.intern(Node::Append(xs, empty1));
    let mixed = p.exprs.intern(Node::Append(xs, numbers));
    let ranks = p.exprs.intern(Node::List(vec![], Elem::Inst(vec![5])));
    let outside = p.exprs.intern(Node::Append(xs, ranks));
    assert!(is(
        &at(&p, 0, vec![], join),
        &Ty::List(Elem::Inst(vec![0, 1]))
    ));
    assert!(is(&at(&p, 0, vec![], same), &Ty::List(Elem::Inst(vec![1]))));
    assert!(at(&p, 0, vec![], mixed).is_none());
    assert!(at(&p, 0, vec![], outside).is_none());
}

#[test]
fn rows_and_binders() {
    let mut p = two_definitions();
    let rows = Ty::List(Elem::Row(0));
    let b0 = p.exprs.intern(Node::Binder(0));
    let b1 = p.exprs.intern(Node::Binder(1));
    let both = p.exprs.intern(Node::Append(b0, b0));
    let mixed = p.exprs.intern(Node::Append(b0, b1));
    let more = vec![rows.clone_for_test(), Ty::List(Elem::Inst(vec![1]))];
    assert!(is(
        &at(&p, 0, more.clone_for_test(), both),
        &Ty::List(Elem::Row(0))
    ));
    assert!(is(
        &at(&p, 1, more.clone_for_test(), both),
        &Ty::List(Elem::Inst(vec![0]))
    ));
    assert!(is(
        &at(&p, 0, more.clone_for_test(), mixed),
        &Ty::List(Elem::Inst(vec![0, 1]))
    ));
}

#[test]
fn choose_violate_range() {
    let mut p = two_definitions();
    let a = p.exprs.intern(Node::Name(0));
    let b = p.exprs.intern(Node::Name(1));
    let yes = p.exprs.intern(Node::Boolean(true));
    let pick = p.exprs.intern(Node::Choose(
        a,
        vec![Branch {
            condition: yes,
            value: b,
        }],
        Ty::Elem(money()),
    ));
    let wrong = p.exprs.intern(Node::Choose(
        a,
        vec![Branch {
            condition: a,
            value: b,
        }],
        Ty::Elem(money()),
    ));
    let stop = p
        .exprs
        .intern(Node::Violate(0, vec![a, yes], Ty::Elem(Elem::Number)));
    let xs = p.exprs.intern(Node::Name(3));
    let bad_goal = p
        .exprs
        .intern(Node::Violate(0, vec![xs], Ty::Elem(Elem::Number)));
    let span = p.exprs.intern(Node::Range(a, b));
    let lo = p.exprs.intern(Node::Lower(span));
    let inside = p.exprs.intern(Node::Member(a, span));
    assert!(is(&at(&p, 0, vec![], pick), &Ty::Elem(money())));
    assert!(at(&p, 0, vec![], wrong).is_none());
    assert!(is(&at(&p, 0, vec![], stop), &Ty::Elem(Elem::Number)));
    assert!(at(&p, 0, vec![], bad_goal).is_none());
    assert!(is(
        &at(&p, 0, vec![], span),
        &Ty::Elem(Elem::Range(crate::ir::syntax::RangeOf::Measure(
            Meas::Dimension(vec![(0, 1)])
        )))
    ));
    assert!(is(&at(&p, 0, vec![], lo), &Ty::Elem(money())));
    assert!(is(&at(&p, 0, vec![], inside), &Ty::Elem(Elem::Boolean)));
    let _ = Part::Text;
}

#[test]
fn units() {
    let mut p = two_definitions();
    let size = number(&mut p, 1);
    p.definitions[1].tables.push(table(0, vec![(7, size)]));
    let me = p.exprs.intern(Node::SelfInstance);
    let ok = p.exprs.intern(Node::Unit(vec![Factor {
        instance: me,
        measure: 0,
        unit: 7,
        exponent: 1,
    }]));
    let missing = p.exprs.intern(Node::Unit(vec![Factor {
        instance: me,
        measure: 0,
        unit: 8,
        exponent: 1,
    }]));
    let zero = p.exprs.intern(Node::Unit(vec![Factor {
        instance: me,
        measure: 0,
        unit: 7,
        exponent: 0,
    }]));
    let nothing = p.exprs.intern(Node::Unit(vec![]));
    assert!(is(&at(&p, 1, vec![], ok), &Ty::Elem(money())));
    assert!(at(&p, 1, vec![], missing).is_none());
    assert!(at(&p, 1, vec![], zero).is_none());
    assert!(at(&p, 1, vec![], nothing).is_none());
    assert!(at(&p, 0, vec![], ok).is_none());
}

#[test]
fn tables_with_keys() {
    let mut p = two_definitions();
    p.definitions[1].key = vec![0];
    let xs = p.exprs.intern(Node::Name(3));
    let index = p.exprs.intern(Node::Index(xs));
    let one = number(&mut p, 1);
    let find = p.exprs.intern(Node::Lookup(index, vec![one]));
    let two_keys = p.exprs.intern(Node::Lookup(index, vec![one, one]));
    let unique = p.exprs.intern(Node::Unique(xs));
    let keyed = Ty::Keyed(vec![1], vec![KeyPart::Plain(Part::Number)]);
    assert!(is(&at(&p, 0, vec![], index), &keyed));
    assert!(is(&at(&p, 0, vec![], find), &Ty::Elem(Elem::Inst(vec![1]))));
    assert!(at(&p, 0, vec![], two_keys).is_none());
    assert!(is(&at(&p, 0, vec![], unique), &Ty::Elem(Elem::Boolean)));
    let rows = p.exprs.intern(Node::First(index));
    assert!(is(&at(&p, 0, vec![], rows), &Ty::Elem(Elem::Inst(vec![1]))));
    let scope = Scope {
        definition: 0,
        binders: vec![],
    };
    assert!(typed_as(&p, &scope, index, &Ty::List(Elem::Inst(vec![1]))));
    // no key: not indexable
    p.definitions[1].key = vec![];
    let mut q = two_definitions();
    let xq = q.exprs.intern(Node::Name(3));
    let iq = q.exprs.intern(Node::Index(xq));
    assert!(at(&q, 0, vec![], iq).is_none());
}

trait CloneForTest {
    fn clone_for_test(&self) -> Self;
}

impl CloneForTest for Ty {
    fn clone_for_test(&self) -> Ty {
        clone_ty(self)
    }
}

impl CloneForTest for Vec<Ty> {
    fn clone_for_test(&self) -> Vec<Ty> {
        let mut out = Vec::new();
        for t in self {
            out.push(clone_ty(t));
        }
        out
    }
}

#[test]
fn refused_inference_rows_never_publish_an_incomplete_slot() {
    use crate::plan::tests::Reservations;

    for grants in 0..=4 {
        let mut typer = Typer::new(0);
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: usize::MAX,
        };
        for expr in 0..8 {
            typer.memo.try_record(expr, (0, None), &mut host).unwrap();
        }
        host.sizes.clear();
        host.grants = grants;
        let result = typer
            .memo
            .try_record(8, (0, Some(Ty::Elem(Elem::Number))), &mut host);
        assert_eq!(host.sizes, [1, 9, 9, 32][..(grants + 1).min(4)]);
        if grants < 4 {
            assert!(matches!(result, Err(Stop::Refused)));
            assert_eq!(typer.memo.rows.len(), 8);
            assert!(typer.recorded(8, 0).is_none());
        } else {
            result.unwrap();
            assert!(matches!(
                typer.recorded(8, 0),
                Some(Some(Ty::Elem(Elem::Number)))
            ));
        }
        for expr in 0..8 {
            assert!(matches!(typer.recorded(expr, 0), Some(None)));
        }
    }
}

#[test]
fn refusing_another_scope_keeps_the_first_inference_result() {
    use crate::plan::tests::Reservations;

    let mut typer = Typer::new(0);
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: usize::MAX,
    };
    typer
        .memo
        .try_record(7, (0, Some(Ty::Elem(Elem::Number))), &mut host)
        .unwrap();
    host.sizes.clear();
    host.grants = 0;
    assert!(matches!(
        typer.memo.try_record(7, (1, None), &mut host),
        Err(Stop::Refused)
    ));
    assert_eq!(host.sizes, [2]);
    assert!(typer.recorded(7, 1).is_none());
    host.grants = 2;
    typer.memo.try_record(7, (1, None), &mut host).unwrap();
    assert_eq!(host.sizes, [2, 2]);
    assert_eq!(typer.memo.rows.len(), 1);
    assert!(matches!(
        typer.recorded(7, 0),
        Some(Some(Ty::Elem(Elem::Number)))
    ));
    assert!(matches!(typer.recorded(7, 1), Some(None)));
}

#[test]
fn inference_writes_copy_the_type_before_publishing_the_row() {
    use crate::plan::tests::Reservations;

    let value = Some(Ty::Keyed(
        vec![0, 1],
        vec![KeyPart::Range(Part::Measure(Meas::Dimension(vec![
            (0, 1),
            (1, -1),
        ])))],
    ));
    let writes = [16, 2, 1, 2, 1, 1, 1];
    for grants in 0..=writes.len() {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants,
        };
        let start = Typer::try_new(4, &mut host);
        if grants == 0 {
            assert!(matches!(start, Err(Stop::Refused)));
            assert_eq!(host.sizes, [16]);
            continue;
        }
        let mut typer = start.unwrap();
        let write = typer.try_remember(3, 0, &value, &mut host);
        if grants < writes.len() {
            assert!(matches!(write, Err(Stop::Refused)));
            assert_eq!(host.sizes, writes[..=grants]);
            assert!(typer.recorded(3, 0).is_none());
        } else {
            write.unwrap();
            assert_eq!(host.sizes, writes);
            let ty = value.as_ref().unwrap();
            assert!(is(typer.recorded(3, 0).unwrap(), ty));
            for allowed in 0..=3 {
                host.sizes.clear();
                host.grants = allowed;
                let hit = typer.try_recall(3, 0, &mut host);
                if allowed < 3 {
                    assert!(matches!(hit, Err(Stop::Refused)));
                    assert_eq!(host.sizes, writes[1..=allowed + 1]);
                } else {
                    assert!(is(&hit.unwrap().unwrap(), ty));
                    assert_eq!(host.sizes, writes[1..4]);
                }
                assert!(is(typer.recorded(3, 0).unwrap(), ty));
            }
        }
    }
}

#[test]
fn a_miss_and_a_cached_type_failure_are_distinct_and_need_no_copy() {
    use crate::plan::tests::Reservations;

    let mut typer = Typer::new(0);
    typer.try_remember(2, 1, &None, &mut Direct).unwrap();
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 0,
    };
    assert!(matches!(typer.try_recall(2, 1, &mut host), Ok(Some(None))));
    assert!(matches!(typer.try_recall(2, 0, &mut host), Ok(None)));
    assert!(matches!(typer.try_recall(3, 1, &mut host), Ok(None)));
    assert!(host.sizes.is_empty());
}

#[test]
fn an_existing_scope_reuses_its_id_even_when_growth_is_refused() {
    use crate::plan::tests::Reservations;

    let mut typer = Typer::new(0);
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 1,
    };
    let id = typer.try_push(0, Ty::Elem(Elem::Text), &mut host).unwrap();
    assert_eq!(id, 1);
    assert_eq!(
        typer.try_push(0, Ty::Elem(Elem::Text), &mut host).unwrap(),
        id
    );
    assert_eq!(host.sizes, [1]);
    assert!(matches!(
        typer.try_push(id, Ty::Elem(Elem::Text), &mut host),
        Err(Stop::Refused)
    ));
    assert_eq!(host.sizes, [1, 2]);
    assert_eq!(typer.scopes.len(), 1);
    assert_eq!(typer.scopes[0].parent, 0);
    assert!(same_ty(&typer.scopes[0].ty, &Ty::Elem(Elem::Text)));
}

#[test]
fn a_refused_operand_is_distinct_from_an_untyped_operand() {
    use crate::plan::tests::Reservations;

    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 0,
    };
    let mut frame = Frame {
        expr: 3,
        scope: 0,
        parts: 2,
        kids: Vec::new(),
        failed: false,
    };
    assert!(matches!(
        try_deliver(&mut frame, Some(Ty::Elem(Elem::Text)), &mut host),
        Err(Stop::Refused)
    ));
    assert_eq!(host.sizes, [1]);
    assert!(frame.kids.is_empty());
    assert!(!frame.failed);
    try_deliver(&mut frame, None, &mut host).unwrap();
    assert_eq!(host.sizes, [1]);
    assert!(frame.kids.is_empty());
    assert!(frame.failed);
}

#[test]
fn inference_reuses_a_sibling_frame_and_stops_before_a_denied_write() {
    use crate::plan::tests::Reservations;

    let mut p = two_definitions();
    let one = number(&mut p, 1);
    let two = number(&mut p, 2);
    let list = p
        .exprs
        .intern(Node::List(vec![one, two, one], Elem::Number));
    let writes = [16, 1, 2, 1, 1, 1, 1, 1, 2, 2, 2, 3, 1, 3, 3];
    for grants in 1..=writes.len() {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants,
        };
        let mut typer = Typer::try_new(0, &mut host).unwrap();
        let result = typer.try_least(None, &p, 0, list, &mut host);
        if grants < writes.len() {
            assert!(matches!(result, Err(Stop::Refused)));
            assert_eq!(host.sizes, writes[..=grants]);
            assert!(typer.recorded(list, 0).is_none());
        } else {
            assert!(is(&result.unwrap(), &Ty::List(Elem::Number)));
            assert_eq!(host.sizes, writes);
            assert!(is(
                &typer.try_least(None, &p, 0, list, &mut host).unwrap(),
                &Ty::List(Elem::Number)
            ));
            assert_eq!(host.sizes, writes);
        }
    }
}

#[test]
fn a_body_funds_inherited_binders_before_its_nearest_binder_and_first_frame() {
    use crate::plan::tests::Reservations;

    let mut p = two_definitions();
    let nearest = p.exprs.intern(Node::Binder(0));
    let outer = p.exprs.intern(Node::Binder(1));
    let inherited = Ty::Elem(Elem::Inst(vec![0, 1]));
    let head = Ty::Elem(Elem::Number);
    let scope = Scope {
        definition: 0,
        binders: vec![inherited],
    };
    for (expr, expected, writes) in [
        (nearest, &head, &[16, 2, 1, 2, 1, 1, 1, 1][..]),
        (
            outer,
            &scope.binders[0],
            &[16, 2, 1, 2, 1, 2, 2, 1, 1, 1][..],
        ),
    ] {
        for grants in 0..=writes.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let answer = try_least_in(None, &p, &scope, Some(&head), expr, &mut host);
            if grants < writes.len() {
                assert!(matches!(answer, Err(Stop::Refused)));
                assert_eq!(host.sizes, writes[..=grants]);
            } else {
                assert!(is(&answer.unwrap(), expected));
                assert_eq!(host.sizes, writes);
            }
        }
    }
}

#[test]
fn list_body_copies_the_element_before_publishing_the_scope() {
    use crate::plan::tests::Reservations;

    let mut p = two_definitions();
    let xs = p.exprs.intern(Node::Name(3));
    let body = p.exprs.intern(Node::Binder(0));
    let map = p.exprs.intern(Node::Map(xs, body));
    for operand in [
        Ty::List(Elem::Inst(vec![0, 1])),
        Ty::Keyed(vec![0, 1], vec![]),
    ] {
        let mut frame = Typer::new(0).frame(&p, map, 0);
        frame.kids.push(operand);
        for grants in 0..=2 {
            let mut typer = Typer::new(0);
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let step = typer.try_step(None, &p, &frame, &mut host);
            if grants < 2 {
                assert!(matches!(step, Err(Stop::Refused)));
                assert!(typer.scopes.is_empty());
                assert_eq!(host.sizes, [2, 1][..=grants]);
            } else {
                assert!(matches!(step, Ok(Step::Eval(e, 1)) if e == body));
                assert_eq!(typer.scopes.len(), 1);
                assert!(matches!(
                    typer.try_step(None, &p, &frame, &mut host),
                    Err(Stop::Refused)
                ));
                assert_eq!(typer.scopes.len(), 1);
                host.grants = 4;
                assert!(
                    matches!(typer.try_step(None, &p, &frame, &mut host), Ok(Step::Eval(e, 1)) if e == body)
                );
                assert_eq!(host.sizes, [2, 1, 2, 2]);
                assert_eq!(typer.scopes.len(), 1);
            }
        }
    }
}

#[test]
fn a_rejected_keyed_element_copies_its_definition_set_without_opening_a_scope() {
    use crate::plan::tests::Reservations;

    let p = two_definitions();
    let typer = Typer::new(0);
    let operand = Ty::Keyed(vec![0, p.definitions.len()], vec![]);
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 0,
    };
    assert!(matches!(
        typer.try_list_base(&p, &operand, &mut host),
        Err(Stop::Refused)
    ));
    host.grants = 2;
    assert!(matches!(
        typer.try_list_base(&p, &operand, &mut host),
        Ok(None)
    ));
    assert_eq!(host.sizes, [2, 2]);
}

#[test]
fn inference_only_copies_a_selected_type_after_accepting_the_operands() {
    use crate::plan::tests::Reservations;

    let mut p = two_definitions();
    let rows = Ty::List(Elem::Inst(vec![1]));
    let xs = p.exprs.intern(Node::Name(3));
    let input = given(&mut p, 3);
    let bind = p.exprs.intern(Node::Binder(0));
    let flag = p.exprs.intern(Node::Boolean(true));
    let fallback = p.exprs.intern(Node::Given(3, Some(xs)));
    let choice = p.exprs.intern(Node::Choose(
        xs,
        vec![Branch {
            condition: flag,
            value: xs,
        }],
        clone_ty(&rows),
    ));
    let violation = p
        .exprs
        .intern(Node::Violate(0, vec![flag], clone_ty(&rows)));
    let mut typer = Typer::new(0);
    let scope = typer.scope_of(&[clone_ty(&rows)]);
    let choices = [clone_ty(&rows), Ty::Elem(Elem::Boolean), clone_ty(&rows)];
    for (expr, kids) in [
        (xs, &choices[..0]),
        (input, &choices[..0]),
        (bind, &choices[..0]),
        (fallback, &choices[..1]),
        (choice, &choices[..]),
        (violation, &choices[1..2]),
    ] {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 0,
        };
        assert!(matches!(
            typer.try_combine(None, &p, expr, scope, kids, &mut host),
            Err(Stop::Refused)
        ));
        host.grants = 2;
        let result = typer
            .try_combine(None, &p, expr, scope, kids, &mut host)
            .unwrap();
        assert!(is(&result, &rows));
        assert_eq!(host.sizes, [1, 1]);
    }
    for (expr, kids) in [
        (fallback, &choices[1..2]),
        (
            choice,
            &[clone_ty(&rows), clone_ty(&rows), clone_ty(&rows)][..],
        ),
        (violation, &choices[..1]),
    ] {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 0,
        };
        assert!(matches!(
            typer.try_combine(None, &p, expr, scope, kids, &mut host),
            Ok(None)
        ));
        assert!(host.sizes.is_empty());
    }
}

#[test]
fn inference_reserves_the_instance_before_the_projected_result() {
    use crate::plan::tests::Reservations;

    let mut p = two_definitions();
    let this = p.exprs.intern(Node::SelfInstance);
    let call = p.exprs.intern(Node::Apply(1, 0, vec![]));
    let rows = Ty::List(Elem::Inst(vec![1]));
    let project = p
        .exprs
        .intern(Node::Project(this, 3, vec![0], clone_ty(&rows)));
    let typer = Typer::new(0);
    let receiver = [Ty::Elem(Elem::Inst(vec![0]))];
    for (expr, kids, expected, count) in [
        (this, &receiver[..0], Ty::Elem(Elem::Inst(vec![0])), 1),
        (call, &receiver[..0], Ty::Elem(Elem::Inst(vec![1])), 1),
        (project, &receiver[..], rows, 2),
    ] {
        for grants in 0..=count {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let answer = typer.try_combine(None, &p, expr, 0, kids, &mut host);
            if grants < count {
                assert!(matches!(answer, Err(Stop::Refused)));
            } else {
                assert!(is(&answer.unwrap(), &expected));
            }
            assert_eq!(host.sizes, vec![1; count.min(grants + 1)]);
        }
    }
}

#[test]
fn list_rules_stop_at_each_refused_copy_and_return_the_checked_type() {
    use crate::plan::tests::Reservations;

    let mut p = two_definitions();
    let xs = p.exprs.intern(Node::Name(3));
    let amount = p.exprs.intern(Node::Name(0));
    let flag = p.exprs.intern(Node::Boolean(true));
    let n = number(&mut p, 2);
    let list = || Ty::List(Elem::Inst(vec![0, 1]));
    let row = || Ty::Elem(Elem::Inst(vec![0, 1]));
    let boolean = || Ty::Elem(Elem::Boolean);
    let numeric = || Ty::Elem(Elem::Number);
    let money_kids = [list(), Ty::Elem(money())];
    let flag_kids = [list(), boolean()];
    let count_kids = [list(), numeric()];
    let typer = Typer::new(0);
    for (node, kids, expected, sizes) in [
        (
            Node::List(vec![], money()),
            &money_kids[..0],
            Ty::List(money()),
            &[1][..],
        ),
        (
            Node::Map(xs, amount),
            &money_kids[..],
            Ty::List(money()),
            &[2, 1],
        ),
        (Node::Filter(xs, flag), &flag_kids[..], list(), &[2]),
        (Node::Find(xs, flag), &flag_kids[..], row(), &[2]),
        (Node::Any(xs, flag), &flag_kids[..], boolean(), &[2]),
        (Node::All(xs, flag), &flag_kids[..], boolean(), &[2]),
        (
            Node::Sort(xs, amount, Direction::Asc),
            &money_kids[..],
            list(),
            &[2],
        ),
        (
            Node::Sum(xs, amount, money()),
            &money_kids[..],
            Ty::Elem(money()),
            &[1, 2],
        ),
        (Node::Product(xs, n), &count_kids[..], numeric(), &[2]),
        (Node::Top(xs, n), &count_kids[..], list(), &[2]),
        (Node::First(xs), &count_kids[..1], row(), &[2]),
        (Node::Last(xs), &count_kids[..1], row(), &[2]),
    ] {
        let expr = p.exprs.intern(node);
        for grants in 0..=sizes.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let answer = typer.try_combine(None, &p, expr, 0, kids, &mut host);
            if grants < sizes.len() {
                assert!(matches!(answer, Err(Stop::Refused)));
            } else {
                assert!(is(&answer.unwrap(), &expected));
            }
            assert_eq!(host.sizes, &sizes[..sizes.len().min(grants + 1)]);
        }
    }
}

#[test]
fn range_results_reserve_the_dimension_and_membership_borrows_it() {
    use crate::ir::syntax::RangeOf;
    use crate::plan::tests::Reservations;

    let mut p = two_definitions();
    let a = p.exprs.intern(Node::Name(0));
    let b = p.exprs.intern(Node::Name(1));
    let span = p.exprs.intern(Node::Range(a, b));
    let range = || Ty::Elem(Elem::Range(RangeOf::Measure(Meas::Dimension(vec![(0, 1)]))));
    let endpoints = [Ty::Elem(money()), Ty::Elem(money())];
    let ranges = [range()];
    let typer = Typer::new(0);
    for (expr, kids, expected) in [
        (span, &endpoints[..], range()),
        (
            p.exprs.intern(Node::Lower(span)),
            &ranges[..],
            Ty::Elem(money()),
        ),
        (
            p.exprs.intern(Node::Upper(span)),
            &ranges[..],
            Ty::Elem(money()),
        ),
    ] {
        for grants in 0..=1 {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let answer = typer.try_combine(None, &p, expr, 0, kids, &mut host);
            if grants == 0 {
                assert!(matches!(answer, Err(Stop::Refused)));
            } else {
                assert!(is(&answer.unwrap(), &expected));
            }
            assert_eq!(host.sizes, [1]);
        }
    }
    let member = p.exprs.intern(Node::Member(a, span));
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 0,
    };
    let answer = typer.try_combine(
        None,
        &p,
        member,
        0,
        &[Ty::Elem(money()), range()],
        &mut host,
    );
    assert!(is(&answer.unwrap(), &Ty::Elem(Elem::Boolean)));
    let wrong = || Ty::Elem(Elem::Measure(Meas::Dimension(vec![(1, 1)])));
    for (expr, kids) in [
        (member, [wrong(), range()]),
        (span, [wrong(), Ty::Elem(money())]),
    ] {
        assert!(matches!(
            typer.try_combine(None, &p, expr, 0, &kids, &mut host),
            Ok(None)
        ));
    }
    assert!(host.sizes.is_empty());
}

#[test]
fn lookup_borrows_the_keys_before_requesting_the_result_definitions() {
    use crate::plan::tests::Reservations;

    let mut p = two_definitions();
    let table = p.exprs.intern(Node::Name(0));
    let code = p.exprs.intern(Node::Name(1));
    let amount = p.exprs.intern(Node::Name(2));
    let expr = p.exprs.intern(Node::Lookup(table, vec![code, amount]));
    let typer = Typer::new(0);
    let mut kids = [
        Ty::Keyed(
            vec![0, 1],
            vec![
                KeyPart::Plain(Part::Text),
                KeyPart::Range(Part::Measure(Meas::Dimension(vec![(0, 1)]))),
            ],
        ),
        Ty::Elem(Elem::Text),
        Ty::Elem(money()),
    ];
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 0,
    };
    assert!(matches!(
        typer.try_combine(None, &p, expr, 0, &kids, &mut host),
        Err(Stop::Refused)
    ));
    assert_eq!(host.sizes, [2]);
    host.grants = 2;
    let answer = typer
        .try_combine(None, &p, expr, 0, &kids, &mut host)
        .unwrap();
    assert!(is(&answer, &Ty::Elem(Elem::Inst(vec![0, 1]))));
    assert_eq!(host.sizes, [2, 2]);
    kids[2] = Ty::Elem(Elem::Measure(Meas::Dimension(vec![(1, 1)])));
    assert!(matches!(
        typer.try_combine(None, &p, expr, 0, &kids, &mut host),
        Ok(None)
    ));
    assert_eq!(host.sizes, [2, 2]);
}

#[test]
fn keyed_list_rules_build_only_the_first_key_and_check_every_definition() {
    use crate::plan::tests::Reservations;

    let mut p = two_definitions();
    p.definitions[0].key = vec![0];
    p.definitions[1].key = vec![0];
    p.definitions[1].members[0].ty = Ty::Elem(money());
    let xs = p.exprs.intern(Node::Name(3));
    let index = p.exprs.intern(Node::Index(xs));
    let unique = p.exprs.intern(Node::Unique(xs));
    let kids = [Ty::List(Elem::Inst(vec![0, 1]))];
    let typer = Typer::new(0);
    let keyed = Ty::Keyed(
        vec![0, 1],
        vec![KeyPart::Plain(Part::Measure(Meas::Dimension(vec![(0, 1)])))],
    );
    let requests = [2, 1, 1];
    for (expr, expected) in [(index, keyed), (unique, Ty::Elem(Elem::Boolean))] {
        for grants in 0..=requests.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let answer = typer.try_combine(None, &p, expr, 0, &kids, &mut host);
            if grants == requests.len() {
                assert!(is(&answer.unwrap(), &expected));
                assert_eq!(host.sizes, requests);
            } else {
                assert!(matches!(answer, Err(Stop::Refused)));
                assert_eq!(host.sizes, requests[..=grants]);
            }
        }
    }

    p.definitions[1].members[0].ty = Ty::Elem(time());
    for expr in [index, unique] {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: requests.len(),
        };
        assert!(matches!(
            typer.try_combine(None, &p, expr, 0, &kids, &mut host),
            Ok(None)
        ));
        assert_eq!(host.sizes, requests);
    }
    p.definitions[0].key.clear();
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 1,
    };
    assert!(matches!(
        typer.try_combine(None, &p, index, 0, &kids, &mut host),
        Ok(None)
    ));
    assert_eq!(host.sizes, [2]);
}

#[test]
fn indexing_local_rows_stops_before_copying_parts_after_an_absent_label() {
    use crate::plan::tests::Reservations;

    let mut p = two_definitions();
    let xs = p.exprs.intern(Node::Name(3));
    let index = p.exprs.intern(Node::Index(xs));
    let kids = [Ty::List(Elem::Row(0))];
    let typer = Typer::new(0);
    p.definitions[0].key = vec![0, 4, 1];
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 3,
    };
    assert!(matches!(
        typer.try_combine(None, &p, index, 0, &kids, &mut host),
        Ok(None)
    ));
    assert_eq!(host.sizes, [1, 3, 1]);

    p.definitions[0].key = vec![0, 1];
    let part = || KeyPart::Plain(Part::Measure(Meas::Dimension(vec![(0, 1)])));
    let expected = Ty::Keyed(vec![0], vec![part(), part()]);
    let requests = [1, 2, 1, 1];
    for grants in 0..=requests.len() {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants,
        };
        let answer = typer.try_combine(None, &p, index, 0, &kids, &mut host);
        if grants < requests.len() {
            assert!(matches!(answer, Err(Stop::Refused)));
            assert_eq!(host.sizes, requests[..=grants]);
        } else {
            assert!(is(&answer.unwrap(), &expected));
            assert_eq!(host.sizes, requests);
        }
    }
}

#[test]
fn append_checks_the_merge_and_moves_equal_elements() {
    use crate::plan::tests::Reservations;

    let mut p = two_definitions();
    let a = p.exprs.intern(Node::Binder(0));
    let b = p.exprs.intern(Node::Binder(1));
    let append = p.exprs.intern(Node::Append(a, b));
    let typer = Typer::new(0);
    for (left, right, expected, requests) in [
        (
            Elem::Inst(vec![0, 1]),
            Elem::Inst(vec![1]),
            Elem::Inst(vec![0, 1]),
            vec![2, 1, 3],
        ),
        (
            Elem::Row(0),
            Elem::Inst(vec![1]),
            Elem::Inst(vec![0, 1]),
            vec![1, 2],
        ),
        (
            Elem::Inst(vec![0]),
            Elem::Row(0),
            Elem::Inst(vec![0]),
            vec![1, 2],
        ),
        (Elem::Row(0), Elem::Row(0), Elem::Row(0), vec![]),
        (Elem::Row(1), Elem::Row(1), Elem::Inst(vec![1]), vec![2]),
        (money(), money(), money(), vec![1, 1]),
    ] {
        let kids = [Ty::List(left), Ty::List(right)];
        let expected = Ty::List(expected);
        for grants in 0..=requests.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let answer = typer.try_combine(None, &p, append, 0, &kids, &mut host);
            if grants == requests.len() {
                assert!(is(&answer.unwrap(), &expected));
                assert_eq!(host.sizes, requests);
            } else {
                assert!(matches!(answer, Err(Stop::Refused)));
                assert_eq!(host.sizes, requests[..=grants]);
            }
        }
    }
}

#[test]
fn unit_checks_all_definitions_before_requesting_factor_storage() {
    use crate::plan::tests::Reservations;

    let mut p = two_definitions();
    let size = number(&mut p, 1);
    p.definitions[1].tables.push(table(0, vec![(7, size)]));
    let instance = p.exprs.intern(Node::SelfInstance);
    let unit = p.exprs.intern(Node::Unit(vec![Factor {
        instance,
        measure: 0,
        unit: 7,
        exponent: 1,
    }]));
    let typer = Typer::new(1);
    for elem in [Elem::Row(1), Elem::Inst(vec![1])] {
        let kids = [Ty::Elem(elem)];
        let requests = [1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 1, 1];
        for grants in 0..=requests.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let answer = typer.try_combine(None, &p, unit, 0, &kids, &mut host);
            assert_eq!(host.sizes, requests[..(grants + 1).min(requests.len())]);
            if grants < requests.len() {
                assert!(matches!(answer, Err(Stop::Refused)));
            } else {
                assert!(is(&answer.unwrap(), &Ty::Elem(money())));
            }
        }
    }
    for elem in [Elem::Row(2), Elem::Inst(vec![1, 0]), Elem::Boolean] {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 0,
        };
        let answer = typer.try_combine(None, &p, unit, 0, &[Ty::Elem(elem)], &mut host);
        assert!(matches!(answer, Ok(None)));
        assert!(host.sizes.is_empty());
    }
}

#[test]
fn primitive_operands_only_reserve_their_nested_storage() {
    use crate::plan::tests::Reservations;

    let mut p = two_definitions();
    let a = p.exprs.intern(Node::Binder(0));
    let b = p.exprs.intern(Node::Binder(1));
    let typer = Typer::new(1);
    let abs = p.exprs.intern(Node::Prim(Op::Abs, vec![a]));
    let sum = p.exprs.intern(Node::Prim(Op::Add, vec![a, b]));
    let extra = p.exprs.intern(Node::Prim(Op::Add, vec![a, b, a]));
    let empty = p.exprs.intern(Node::Prim(Op::Add, vec![]));
    let amount = || Ty::Elem(money());
    for (expr, kids) in [(abs, vec![amount()]), (sum, vec![amount(), amount()])] {
        let count = kids.len() + 1;
        for grants in 0..=count {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let answer = typer.try_combine(None, &p, expr, 0, &kids, &mut host);
            if grants == count {
                assert!(is(&answer.unwrap(), &amount()));
                assert_eq!(host.sizes, vec![1; count]);
            } else {
                assert!(matches!(answer, Err(Stop::Refused)));
                assert_eq!(host.sizes, vec![1; grants + 1]);
            }
        }
    }
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 0,
    };
    for (expr, kids) in [
        (extra, vec![amount(), amount(), amount()]),
        (empty, vec![]),
        (sum, vec![amount(), Ty::List(money())]),
    ] {
        assert!(matches!(
            typer.try_combine(None, &p, expr, 0, &kids, &mut host),
            Ok(None)
        ));
    }
    let number = Ty::Elem(Elem::Number);
    let answer = typer.try_combine(
        None,
        &p,
        sum,
        0,
        &[Ty::Elem(Elem::Number), Ty::Elem(Elem::Number)],
        &mut host,
    );
    assert!(is(&answer.unwrap(), &number));
    assert!(host.sizes.is_empty());
}
