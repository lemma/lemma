//! The abstract step against brute force: on small worlds whose places have finite sets of
//! outcomes, the outcomes and the reads of the abstract step are those of the concrete `step` over
//! every memo that gives each place one of its outcomes or none (Lean `Memo` is partial), closed
//! as a `Rep`. A set that is `Top` is given with a witness of every class (a `present` violation,
//! a final one, rigid values of the type the rule reads), so the finite brute force reaches every
//! class of the closed set.

use super::{
    abstract_step, is_element, open_reads_outcome, row_path, supplied_outcomes,
    try_abstract_member, AResult, ReadReps,
};
use crate::eval::cells::{
    element, frame_extend, frame_instance, instance_of_value, instance_path, list_len, make_frame,
    make_instance, member_place, path_push, thunk_pending, thunk_ready, value_bool, value_inst,
    value_list, value_num,
};
use crate::eval::context::{Ctx, Prepared};
use crate::eval::heap::{Arg, Cell, Heap, Requirement, Seg};
use crate::eval::keyed::{key_len, key_place, keyed_out};
use crate::eval::outcome::{Entry, Memo, Outcome, Place, Stepped};
use crate::eval::outcomes::{raise, strict, Strict};
use crate::eval::paths::{follow_alone, Followed, NamedPaths};
use crate::eval::query::table::{Halt, Rep};
use crate::eval::reads::element_place;
use crate::eval::request::{ReqVal, Request};
use crate::eval::table::KeyTable;
use crate::ir::annotations::Annotations;
use crate::ir::program::{
    Branch, Definition, Exprs, Factor, MeasureDecl, Member, Node, Program, Table, UnitRow,
};
use crate::ir::syntax::{Direction, Elem, Meas, Op, Ty};
use crate::math::rationals;

fn num_ty() -> Ty {
    Ty::Elem(Elem::Number)
}

fn member(label: usize, ty: Ty, expr: usize) -> Member {
    Member {
        row_arguments: Vec::new(),
        label,
        ty,
        about: label,
        expr,
    }
}

fn prepared(exprs: Exprs, definitions: Vec<Definition>, measures: Vec<MeasureDecl>) -> Prepared {
    let program = Program {
        exprs,
        definitions,
        measures,
        root: 0,
    };
    let annotations = Annotations {
        nodes: Vec::new(),
        members: Vec::new(),
        sizes: Vec::new(),
        unit_ranks: Vec::new(),
    };
    Prepared::new(program, annotations).expect("BUG: the machine has room for the program")
}

fn plain(members: Vec<Member>) -> Definition {
    Definition {
        members,
        key: Vec::new(),
        tables: Vec::new(),
    }
}

fn num(heap: &mut Heap, n: i64) -> Outcome {
    Outcome::Val(value_num(heap, rationals::from_i64(n)))
}

fn boolean(heap: &mut Heap, b: bool) -> Outcome {
    Outcome::Val(value_bool(heap, b))
}

fn present(ctx: Ctx, heap: &mut Heap, frame: usize) -> Outcome {
    raise(ctx, heap, frame, Requirement::Present)
}

fn fin(ctx: Ctx, heap: &mut Heap, frame: usize) -> Outcome {
    raise(ctx, heap, frame, Requirement::DivisorNotZero)
}

/// A `Top` set of a value read as a number: every class.
fn top_num(ctx: Ctx, heap: &mut Heap, frame: usize) -> Vec<Outcome> {
    vec![
        present(ctx, heap, frame),
        fin(ctx, heap, frame),
        num(heap, 2),
        num(heap, 3),
    ]
}

/// A `Top` set of a condition: every class (a condition reads only booleans and violations).
fn top_bool(ctx: Ctx, heap: &mut Heap, frame: usize) -> Vec<Outcome> {
    vec![
        present(ctx, heap, frame),
        fin(ctx, heap, frame),
        boolean(heap, true),
        boolean(heap, false),
    ]
}

fn inst(heap: &mut Heap, d: usize, app: usize) -> (usize, Outcome) {
    let path = path_push(heap, 0, Seg::Application(app));
    let j = make_instance(heap, d, path, Vec::new());
    (j, Outcome::Val(value_inst(heap, j)))
}

/// The sets of outcomes of places.
struct World {
    places: Vec<Place>,
    sets: Vec<Vec<Outcome>>,
}

impl World {
    fn new() -> World {
        World {
            places: Vec::new(),
            sets: Vec::new(),
        }
    }

    fn set(&mut self, p: Place, os: Vec<Outcome>) {
        self.places.push(p);
        self.sets.push(os);
    }

    fn reps(&self, heap: &Heap) -> ReadReps {
        let mut reps = ReadReps::new();
        let mut i = 0;
        while i < self.places.len() {
            let mut rep = Rep::empty();
            let mut k = 0;
            while k < self.sets[i].len() {
                rep = Rep::add(heap, &rep, self.sets[i][k]);
                k += 1;
            }
            reps.give(self.places[i], rep);
            i += 1;
        }
        reps
    }
}

/// What following the paths that the value supplied at a `given` names gives.
fn followed_at(ctx: Ctx, heap: &mut Heap, place: Place) -> Followed {
    if let Node::Given(l, _) = &ctx.program.exprs.nodes[place.expr] {
        let instance = frame_instance(heap, place.frame);
        let base = instance_path(heap, instance);
        let key = path_push(heap, base, Seg::Label(*l));
        if let Some(rv) = ctx.request.lookup(key) {
            let mut named = NamedPaths::new(ctx.program.root);
            let mut met = Memo::new();
            return match follow_alone(ctx, heap, &mut named, &mut met, place, (*l, rv)) {
                Ok(followed) => followed,
                Err(_) => panic!("the test values have room"),
            };
        }
    }
    Followed::new()
}

/// The concrete `step` over every memo of the world: each place none or one of its outcomes.
fn brute(ctx: Ctx, heap: &mut Heap, world: &World, place: Place) -> AResult {
    let n = world.places.len();
    let mut choice = vec![0usize; n];
    let mut rep = Rep::empty();
    let mut reads = Vec::new();
    let mut seen = KeyTable::new();
    let mut more = true;
    while more {
        let mut memo = Memo::new();
        let mut i = 0;
        while i < n {
            if choice[i] > 0 {
                memo.push(Entry {
                    place: world.places[i],
                    outcome: world.sets[i][choice[i] - 1],
                });
            }
            i += 1;
        }
        let mut named = NamedPaths::new(ctx.program.root);
        let stepped = named
            .step(ctx, heap, &memo, place, 0, true)
            .expect("a step of a test has room");
        if let Stepped::Done(rs, o) = stepped {
            rep = Rep::add(heap, &rep, o);
            let mut k = 0;
            while k < rs.len() {
                if seen.insert((rs[k].frame, rs[k].expr, 0), 0) {
                    reads.push(rs[k]);
                }
                k += 1;
            }
        }
        let mut i = 0;
        more = false;
        while !more && i < n {
            if choice[i] < world.sets[i].len() {
                choice[i] += 1;
                more = true;
            } else {
                choice[i] = 0;
                i += 1;
            }
        }
    }
    AResult { rep, reads }
}

fn done(a: Result<AResult, Halt>) -> AResult {
    match a {
        Ok(r) => r,
        Err(Halt::Need(p)) => panic!("the world gives every place, not ({}, {})", p.frame, p.expr),
        Err(Halt::Stop(_)) => panic!("a small world has room"),
    }
}

fn same_reads(a: &[Place], b: &[Place]) -> bool {
    let mut t = KeyTable::new();
    let mut i = 0;
    while i < a.len() {
        t.insert((a[i].frame, a[i].expr, 0), 0);
        i += 1;
    }
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < b.len() {
        same = t.get((b[i].frame, b[i].expr, 0)).is_some();
        i += 1;
    }
    same
}

/// What the brute force adds to the concrete `step`: nothing; the premise `hc` (no rule of an
/// operator with a body over a list whose place is `Top`, which changes); or the rule `AStep.keys`
/// (`KeysW`, each element and key place read on its own) of `unique` and `index`.
#[derive(Clone, Copy)]
enum Check {
    Step,
    Blocked(Place),
    Keys(Place),
}

/// The abstract step of a place equals the brute force over the world.
fn agrees(ctx: Ctx, heap: &mut Heap, world: &World, place: Place) -> AResult {
    agrees_checked(ctx, heap, world, place, Check::Step)
}

/// The brute force of a world, with what `check` adds.
fn expected(ctx: Ctx, heap: &mut Heap, world: &World, place: Place, check: Check) -> AResult {
    match check {
        Check::Step => brute(ctx, heap, world, place),
        Check::Blocked(rho) => {
            let mut rep = Rep::empty();
            let set = set_of(world, rho);
            let mut i = 0;
            while i < set.len() {
                rep = Rep::add(heap, &rep, set[i]);
                i += 1;
            }
            if rep.is_top() {
                AResult {
                    rep: Rep::empty(),
                    reads: Vec::new(),
                }
            } else {
                brute(ctx, heap, world, place)
            }
        }
        Check::Keys(rho) => {
            let a = brute(ctx, heap, world, place);
            let b = brute_keys(ctx, heap, world, place, rho);
            let mut reads = a.reads;
            let mut i = 0;
            while i < b.reads.len() {
                if !contains(&reads, b.reads[i]) {
                    reads.push(b.reads[i]);
                }
                i += 1;
            }
            AResult {
                rep: Rep::join(&a.rep, &b.rep),
                reads,
            }
        }
    }
}

fn contains(ps: &[Place], p: Place) -> bool {
    let mut i = 0;
    while i < ps.len() {
        if ps[i].frame == p.frame && ps[i].expr == p.expr {
            return true;
        }
        i += 1;
    }
    false
}

/// The set of a place in a world, empty when the world gives it none.
fn set_of(world: &World, p: Place) -> Vec<Outcome> {
    let mut i = 0;
    while i < world.places.len() {
        if world.places[i].frame == p.frame && world.places[i].expr == p.expr {
            return world.sets[i].clone();
        }
        i += 1;
    }
    Vec::new()
}

/// The abstract step of a place equals the brute force over the world, with what `check` adds.
fn agrees_checked(ctx: Ctx, heap: &mut Heap, world: &World, place: Place, check: Check) -> AResult {
    let mut reps = world.reps(heap);
    reps.followed = followed_at(ctx, heap, place);
    let a = done(abstract_step(ctx, heap, &reps, place, &mut Vec::new()));
    let b = expected(ctx, heap, world, place, check);
    assert!(
        Rep::same(&a.rep, &b.rep),
        "the outcomes agree: abstract {} brute {} sets {:?}",
        show(&a.rep),
        show(&b.rep),
        world.sets.iter().map(|s| s.len()).collect::<Vec<_>>()
    );
    assert!(
        same_reads(&a.reads, &b.reads),
        "the reads agree: abstract {} brute {} sets {:?}",
        a.reads.len(),
        b.reads.len(),
        world.sets.iter().map(|s| s.len()).collect::<Vec<_>>()
    );
    a
}

/// A set closed as a `Rep` stands for more outcomes than it lists when it is `Top` (`MayOut.free`,
/// `MayOut.split`: two rigid values apart give every violation and every rigid value): such a set
/// is given a witness of every class, so that the brute force reaches them. A condition reads both
/// booleans.
fn saturate(ctx: Ctx, heap: &mut Heap, place: Place, set: &[Outcome], cond: bool) -> Vec<Outcome> {
    let mut out = set.to_vec();
    let mut rep = Rep::empty();
    let mut i = 0;
    while i < set.len() {
        rep = Rep::add(heap, &rep, set[i]);
        i += 1;
    }
    if rep.is_top() {
        out.push(present(ctx, heap, place.frame));
        out.push(fin(ctx, heap, place.frame));
        if cond {
            out.push(boolean(heap, true));
            out.push(boolean(heap, false));
        }
    }
    out
}

/// Every choice of a candidate set for each place, saturated, each checked; `conds` says which
/// places are conditions.
fn agrees_on_all(
    ctx: Ctx,
    heap: &mut Heap,
    places: &[Place],
    candidates: &[Vec<Vec<Outcome>>],
    conds: &[bool],
    place: Place,
) -> usize {
    agrees_on_all_checked(ctx, heap, places, candidates, conds, place, Check::Step)
}

/// `agrees_on_all`, with what `check` adds to the brute force.
fn agrees_on_all_checked(
    ctx: Ctx,
    heap: &mut Heap,
    places: &[Place],
    candidates: &[Vec<Vec<Outcome>>],
    conds: &[bool],
    place: Place,
    check: Check,
) -> usize {
    let n = places.len();
    let mut choice = vec![0usize; n];
    let mut count = 0;
    let mut more = true;
    while more {
        let mut world = World::new();
        let mut i = 0;
        while i < n {
            let set = saturate(ctx, heap, places[i], &candidates[i][choice[i]], conds[i]);
            world.set(places[i], set);
            i += 1;
        }
        agrees_checked(ctx, heap, &world, place, check);
        count += 1;
        let mut i = 0;
        more = false;
        while !more && i < n {
            if choice[i] + 1 < candidates[i].len() {
                choice[i] += 1;
                more = true;
            } else {
                choice[i] = 0;
                i += 1;
            }
        }
    }
    count
}

fn show(r: &Rep) -> String {
    match r {
        Rep::Top(p) => format!("Top({} {} {})", p.lists.len(), p.insts.len(), p.other.len()),
        Rep::Single(v) => format!("Single({})", v),
        Rep::Plain(f, p) => format!(
            "Plain({} {} {} {})",
            f,
            p.lists.len(),
            p.insts.len(),
            p.other.len()
        ),
    }
}

#[test]
fn strict_folds_keep_one_read_for_a_repeated_operand_across_refusals() {
    use super::{try_fold_operands, try_strict_fold, Fold};
    use crate::eval::query::table::Parts;
    use crate::eval::storage::Reservations;

    let mut exprs = Exprs::new();
    let x = exprs.intern(Node::Name(0));
    let twice = exprs.intern(Node::Prim(Op::Add, vec![x, x]));
    let program = prepared(
        exprs,
        vec![plain(vec![member(0, num_ty(), twice)])],
        Vec::new(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&program, &request);

    for (has_value, has_final, has_missing) in [
        (false, false, false),
        (true, false, false),
        (false, true, false),
        (true, true, false),
        (false, false, true),
    ] {
        Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let root = make_instance(&mut heap, 0, 0, Vec::new());
            let frame = make_frame(&mut heap, root, Some(0));
            let input = Place { frame, expr: x };
            let target = Place { frame, expr: twice };
            let one = num(&mut heap, 1);
            let final_source = fin(ctx, &mut heap, frame);
            let mut world = World::new();
            let mut outcomes = Vec::new();
            let mut expected = Rep::empty();
            if has_value {
                outcomes.push(one);
                let two = num(&mut heap, 2);
                expected = Rep::of_outcome(&heap, two);
            }
            if has_final {
                outcomes.push(final_source);
                expected = Rep::join(&expected, &Rep::of_outcome(&heap, final_source));
            }
            if has_missing {
                outcomes.push(present(ctx, &mut heap, frame));
                expected = Rep::Top(Parts::empty());
            }
            world.set(input, outcomes);
            let reps = world.reps(&heap);
            let operands =
                try_fold_operands(ctx, &heap, target, &ctx.program.exprs.nodes[twice], host)?
                    .expect("BUG: addition must have operands");
            assert_eq!(operands.len(), 2);
            for operand in &operands {
                assert_eq!((operand.frame, operand.expr), (frame, x));
            }
            let fold = Fold {
                operands,
                violate: false,
            };
            let result = match try_strict_fold(ctx, &mut heap, &reps, target, &fold, host) {
                Ok(result) => result,
                Err(Halt::Stop(reason)) => return Err(reason),
                Err(Halt::Need(_)) => panic!("BUG: the operand has an outcome set"),
            };
            assert!(Rep::same(&result.rep, &expected));
            let reads = result
                .reads
                .iter()
                .map(|p| (p.frame, p.expr))
                .collect::<Vec<_>>();
            if !has_value && !has_final && !has_missing {
                assert!(reads.is_empty());
            } else {
                assert_eq!(reads, [(frame, x)]);
            }
            Ok(())
        });
    }
}

#[test]
fn prim_folds_per_operand() {
    let mut e = Exprs::new();
    let x = e.intern(Node::Name(0));
    let y = e.intern(Node::Name(1));
    let add = e.intern(Node::Prim(Op::Add, vec![x, y]));
    let div = e.intern(Node::Prim(Op::Div, vec![x, y]));
    let twice = e.intern(Node::Prim(Op::Add, vec![x, x]));
    let p = prepared(
        e,
        vec![plain(vec![
            member(0, num_ty(), add),
            member(1, num_ty(), div),
            member(2, num_ty(), twice),
        ])],
        Vec::new(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(0));
    let px = Place { frame: f, expr: x };
    let py = Place { frame: f, expr: y };
    let one = num(&mut heap, 1);
    let zero = num(&mut heap, 0);
    let five = num(&mut heap, 5);
    let fv = fin(ctx, &mut heap, f);
    let pv = present(ctx, &mut heap, f);
    let mut top = top_num(ctx, &mut heap, f);
    top.push(one);
    let cands = vec![
        Vec::new(),
        vec![one],
        vec![zero],
        vec![one, five],
        vec![fv],
        vec![one, fv],
        vec![pv],
        top,
    ];
    let places = [px, py];
    let all = [cands.clone(), cands.clone()];
    let mut n = 0;
    n += agrees_on_all(
        ctx,
        &mut heap,
        &places,
        &all,
        &[false, false],
        Place {
            frame: f,
            expr: add,
        },
    );
    n += agrees_on_all(
        ctx,
        &mut heap,
        &places,
        &all,
        &[false, false],
        Place {
            frame: f,
            expr: div,
        },
    );
    // one place read twice has one outcome: x + x over {1, 5} is {2, 10}, never 6
    n += agrees_on_all(
        ctx,
        &mut heap,
        &places,
        &all,
        &[false, false],
        Place {
            frame: f,
            expr: twice,
        },
    );
    assert_eq!(n, 3 * 64);
    let mut w = World::new();
    w.set(px, vec![one]);
    w.set(py, vec![five]);
    let r = agrees(
        ctx,
        &mut heap,
        &w,
        Place {
            frame: f,
            expr: add,
        },
    );
    assert!(matches!(r.rep, Rep::Single(_)));
}

#[test]
fn range_member_ends_and_violate() {
    let mut e = Exprs::new();
    let x = e.intern(Node::Name(0));
    let y = e.intern(Node::Name(1));
    let range = e.intern(Node::Range(x, y));
    let lower = e.intern(Node::Lower(x));
    let upper = e.intern(Node::Upper(x));
    let member_of = e.intern(Node::Member(x, y));
    let violate = e.intern(Node::Violate(3, vec![x, y], num_ty()));
    let p = prepared(
        e,
        vec![plain(vec![member(0, num_ty(), range)]), plain(Vec::new())],
        Vec::new(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(0));
    let px = Place { frame: f, expr: x };
    let py = Place { frame: f, expr: y };
    let one = num(&mut heap, 1);
    let four = num(&mut heap, 4);
    let fv = fin(ctx, &mut heap, f);
    let top = top_num(ctx, &mut heap, f);
    let nums = vec![
        Vec::new(),
        vec![one],
        vec![one, four],
        vec![fv],
        vec![four, fv],
        top.clone(),
    ];
    let places = [px, py];
    let all = [nums.clone(), nums.clone()];
    agrees_on_all(
        ctx,
        &mut heap,
        &places,
        &all,
        &[false, false],
        Place {
            frame: f,
            expr: range,
        },
    );
    // ranges as operands of lower, upper and member
    let r14 = crate::eval::lists::range_out(&mut heap, &[value_of(one), value_of(four)]);
    let r14 = r14.expect("a range of two numbers");
    let r11 = crate::eval::lists::range_out(&mut heap, &[value_of(one), value_of(one)]);
    let r11 = r11.expect("a range of two numbers");
    let ranges = vec![
        Vec::new(),
        vec![r14],
        vec![r14, r11],
        vec![fv, r11],
        vec![present(ctx, &mut heap, f), r14],
    ];
    let one_place = [px];
    let only = [ranges.clone()];
    agrees_on_all(
        ctx,
        &mut heap,
        &one_place,
        &only,
        &[false],
        Place {
            frame: f,
            expr: lower,
        },
    );
    agrees_on_all(
        ctx,
        &mut heap,
        &one_place,
        &only,
        &[false],
        Place {
            frame: f,
            expr: upper,
        },
    );
    let both = [nums.clone(), ranges.clone()];
    agrees_on_all(
        ctx,
        &mut heap,
        &places,
        &both,
        &[false, false],
        Place {
            frame: f,
            expr: member_of,
        },
    );
    // violate reads any values, instances included
    let (_, j1) = inst(&mut heap, 1, 1);
    let (_, j2) = inst(&mut heap, 1, 2);
    let any = vec![
        Vec::new(),
        vec![one],
        vec![j1, j2],
        vec![j1, fv],
        vec![present(ctx, &mut heap, f)],
    ];
    let both = [any.clone(), any.clone()];
    agrees_on_all(
        ctx,
        &mut heap,
        &places,
        &both,
        &[false, false],
        Place {
            frame: f,
            expr: violate,
        },
    );
}

fn value_of(o: Outcome) -> usize {
    match o {
        Outcome::Val(v) => v,
        Outcome::Violation(_) => panic!("a value"),
    }
}

#[test]
fn choose_and_junctions_branch_on_conditions() {
    let mut e = Exprs::new();
    let c1 = e.intern(Node::Name(0));
    let c2 = e.intern(Node::Name(1));
    let v1 = e.intern(Node::Name(2));
    let d = e.intern(Node::Name(3));
    let choose = e.intern(Node::Choose(
        d,
        vec![
            Branch {
                condition: c1,
                value: v1,
            },
            Branch {
                condition: c2,
                value: c1,
            },
        ],
        Ty::Elem(Elem::Boolean),
    ));
    let and = e.intern(Node::And(vec![c1, c2, c1]));
    let or = e.intern(Node::Or(vec![c1, c2]));
    let p = prepared(
        e,
        vec![plain(vec![member(0, num_ty(), choose)])],
        Vec::new(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(0));
    let at = |expr: usize| Place { frame: f, expr };
    let t = boolean(&mut heap, true);
    let fa = boolean(&mut heap, false);
    let fv = fin(ctx, &mut heap, f);
    let pv = present(ctx, &mut heap, f);
    let top = top_bool(ctx, &mut heap, f);
    let conds = vec![
        Vec::new(),
        vec![t],
        vec![fa],
        vec![t, fa],
        vec![fv],
        vec![fa, fv],
        vec![pv],
        top,
    ];
    let seven = num(&mut heap, 7);
    let values = vec![Vec::new(), vec![seven], vec![fv], vec![pv]];
    let places = [at(c1), at(c2), at(v1), at(d)];
    let all = [conds.clone(), conds.clone(), values.clone(), values.clone()];
    let n = agrees_on_all(
        ctx,
        &mut heap,
        &places,
        &all,
        &[true, true, false, false],
        at(choose),
    );
    assert_eq!(n, 8 * 8 * 4 * 4);
    let places = [at(c1), at(c2)];
    let all = [conds.clone(), conds.clone()];
    agrees_on_all(ctx, &mut heap, &places, &all, &[true, true], at(and));
    agrees_on_all(ctx, &mut heap, &places, &all, &[true, true], at(or));
}

#[test]
fn selectors_pass_their_read_on() {
    let mut e = Exprs::new();
    let fallback = e.intern(Node::Number(rationals::from_i64(9)));
    let a = e.intern(Node::Name(0));
    let g = e.intern(Node::Given(1, Some(a)));
    let gp = e.intern(Node::Given(2, None));
    let b0 = e.intern(Node::Binder(0));
    let me = e.intern(Node::SelfInstance);
    let p = prepared(
        e,
        vec![plain(vec![
            member(0, num_ty(), fallback),
            member(1, num_ty(), g),
            member(2, num_ty(), gp),
            member(3, num_ty(), me),
        ])],
        Vec::new(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(1));
    let m0 = member_place(&mut heap, root, 0, fallback);
    let (_, j1) = inst(&mut heap, 0, 1);
    let (_, j2) = inst(&mut heap, 0, 2);
    let fv = fin(ctx, &mut heap, f);
    let top = top_num(ctx, &mut heap, f);
    let mut top_inst = top.clone();
    top_inst.push(j1);
    let thunks = vec![thunk_pending(&mut heap, me, f)];
    let list = Outcome::Val(value_list(&mut heap, thunks));
    let sets = vec![
        Vec::new(),
        vec![j1],
        vec![j1, j2, fv],
        top.clone(),
        top_inst,
        vec![list, fv],
    ];
    // name: the member's place
    agrees_on_all(
        ctx,
        &mut heap,
        &[m0],
        std::slice::from_ref(&sets),
        &[false],
        Place { frame: f, expr: a },
    );
    // given with a fallback that no request supplies: the fallback
    let pa = Place { frame: f, expr: a };
    agrees_on_all(
        ctx,
        &mut heap,
        &[pa],
        std::slice::from_ref(&sets),
        &[false],
        Place { frame: f, expr: g },
    );
    // given with neither: present, reading nothing
    let r = agrees(ctx, &mut heap, &World::new(), Place { frame: f, expr: gp });
    assert!(r.rep.is_top() && r.reads.is_empty());
    // a binder at a position: its thunk; at the position 0: the unknown element, no step
    let t = thunk_pending(&mut heap, a, f);
    let f1 = frame_extend(&mut heap, f, b0, t, 1);
    agrees_on_all(
        ctx,
        &mut heap,
        &[pa],
        std::slice::from_ref(&sets),
        &[false],
        Place {
            frame: f1,
            expr: b0,
        },
    );
    let f0 = frame_extend(&mut heap, f, b0, t, 0);
    assert!(is_element(
        ctx,
        &heap,
        Place {
            frame: f0,
            expr: b0
        }
    ));
    let r = done(abstract_step(
        ctx,
        &mut heap,
        &ReadReps::new(),
        Place {
            frame: f0,
            expr: b0,
        },
        &mut Vec::new(),
    ));
    assert!(r.rep.is_empty() && r.reads.is_empty());
    // a ready binder reads nothing
    let ready = thunk_ready(&mut heap, value_of(j1));
    let fr = frame_extend(&mut heap, f, b0, ready, 2);
    agrees(
        ctx,
        &mut heap,
        &World::new(),
        Place {
            frame: fr,
            expr: b0,
        },
    );
}

#[test]
fn projection_reads_the_member_of_each_instance() {
    let mut e = Exprs::new();
    let x = e.intern(Node::Name(0));
    let seven = e.intern(Node::Number(rationals::from_i64(7)));
    let proj = e.intern(Node::Project(x, 0, vec![1], num_ty()));
    let p = prepared(
        e,
        vec![
            plain(vec![member(0, num_ty(), proj)]),
            plain(vec![member(0, num_ty(), seven)]),
        ],
        Vec::new(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let input = || {
        let mut heap = Heap::new();
        let root = make_instance(&mut heap, 0, 0, Vec::new());
        let f = make_frame(&mut heap, root, Some(0));
        let px = Place { frame: f, expr: x };
        let (i1, j1) = inst(&mut heap, 1, 1);
        let (i2, j2) = inst(&mut heap, 1, 2);
        let three = num(&mut heap, 3);
        (heap, f, px, i1, j1, i2, j2, three)
    };
    let (mut heap, f, px, i1, j1, i2, j2, three) = input();
    let m1 = member_place(&mut heap, i1, 0, seven);
    let m2 = member_place(&mut heap, i2, 0, seven);
    let fv = fin(ctx, &mut heap, f);
    let pv = present(ctx, &mut heap, f);
    let operands = vec![
        Vec::new(),
        vec![j1],
        vec![j1, j2],
        vec![j2, fv],
        vec![pv, j1],
        vec![fv],
    ];
    let members = vec![
        Vec::new(),
        vec![three],
        vec![fv],
        top_num(ctx, &mut heap, f),
    ];
    let places = [px, m1, m2];
    let all = [operands.clone(), members.clone(), members.clone()];
    agrees_on_all(
        ctx,
        &mut heap,
        &places,
        &all,
        &[false, false, false],
        Place {
            frame: f,
            expr: proj,
        },
    );
    // AStep.member: every outcome of the member of each instance the operand may be
    let mut w = World::new();
    w.set(px, vec![j1, j2, pv]);
    w.set(m1, vec![three]);
    w.set(m2, Vec::new());
    let reps = w.reps(&heap);
    let r = done(try_abstract_member(
        ctx,
        &mut heap,
        &reps,
        Place {
            frame: f,
            expr: proj,
        },
        &mut Vec::new(),
        &mut super::Direct,
    ));
    assert!(matches!(r.rep, Rep::Single(v) if v == value_of(three)));
    assert!(same_reads(&r.reads, &[px, m1]));

    // Replay from before either projection frame exists.
    for complete in [false, true] {
        let mut world = World::new();
        world.set(px, vec![j1, j2]);
        if complete {
            world.set(m1, vec![three]);
            world.set(m2, vec![three]);
        }
        let assigned = world.reps(&heap);
        for run in [
            super::try_abstract_member::<crate::eval::storage::Reservations>,
            super::try_abstract_step,
        ] {
            crate::eval::storage::Reservations::check_prefixes(|host| {
                let (mut branch, ..) = input();
                let mut more = vec![px];
                let target = Place {
                    frame: f,
                    expr: proj,
                };
                match run(ctx, &mut branch, &assigned, target, &mut more, host) {
                    Err(Halt::Stop(reason)) => return Err(reason),
                    Err(Halt::Need(first)) => {
                        assert!(!complete);
                        assert_eq!((first.frame, first.expr), (m1.frame, m1.expr));
                        assert_eq!(more.len(), 2);
                        assert_eq!((more[1].frame, more[1].expr), (m2.frame, m2.expr));
                    }
                    Ok(answer) => {
                        assert!(complete);
                        assert!(Rep::same(&answer.rep, &r.rep));
                        assert_eq!(more.len(), 1);
                        assert_eq!(answer.reads.len(), 3);
                        for (read, expected) in answer.reads.iter().zip([px, m1, m2]) {
                            assert_eq!((read.frame, read.expr), (expected.frame, expected.expr));
                        }
                    }
                }
                assert_eq!((more[0].frame, more[0].expr), (px.frame, px.expr));
                Ok(())
            });
        }
    }
}

/// A definition with a measure `0` of its own whose unit `0` has the size `size`.
fn unit_definition(members: Vec<Member>, size: usize) -> Definition {
    Definition {
        members,
        key: Vec::new(),
        tables: vec![Table {
            measure: 0,
            rows: vec![UnitRow { name: 0, size }],
        }],
    }
}

#[test]
fn units_and_sizes() {
    let mut e = Exprs::new();
    let size = e.intern(Node::Number(rationals::from_i64(100)));
    let x = e.intern(Node::Name(0));
    let y = e.intern(Node::Name(1));
    let unit = e.intern(Node::Unit(vec![
        Factor {
            instance: x,
            measure: 0,
            unit: 0,
            exponent: 1,
        },
        Factor {
            instance: y,
            measure: 0,
            unit: 0,
            exponent: -1,
        },
    ]));
    let dim = Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, 1)])));
    let p = prepared(
        e,
        vec![unit_definition(vec![member(0, dim, unit)], size)],
        vec![MeasureDecl::Own],
    );
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(0));
    let (i1, j1) = inst(&mut heap, 0, 1);
    let (i2, j2) = inst(&mut heap, 0, 2);
    let s1f = make_frame(&mut heap, i1, None);
    let s2f = make_frame(&mut heap, i2, None);
    let size_of = ctx.size_of_expr(0, 0);
    let s1 = Place {
        frame: s1f,
        expr: size_of,
    };
    let s2 = Place {
        frame: s2f,
        expr: size_of,
    };
    let fv = fin(ctx, &mut heap, f);
    let pv = present(ctx, &mut heap, f);
    let two = num(&mut heap, 2);
    let five = num(&mut heap, 5);
    let instances = vec![
        Vec::new(),
        vec![j1],
        vec![j1, j2],
        vec![j2, fv],
        vec![pv, j1],
    ];
    let sizes = vec![
        Vec::new(),
        vec![two],
        vec![two, five],
        vec![fv],
        top_num(ctx, &mut heap, f),
    ];
    let places = [
        Place { frame: f, expr: x },
        Place { frame: f, expr: y },
        s1,
        s2,
    ];
    let all = [
        instances.clone(),
        instances.clone(),
        sizes.clone(),
        sizes.clone(),
    ];
    let n = agrees_on_all(
        ctx,
        &mut heap,
        &places,
        &all,
        &[false, false, false, false],
        Place {
            frame: f,
            expr: unit,
        },
    );
    assert_eq!(n, 5 * 5 * 5 * 5);
    // the size of a unit: its row, a size not above zero a violation
    let row = Place {
        frame: s1f,
        expr: size,
    };
    let zero = num(&mut heap, 0);
    let rows = vec![
        Vec::new(),
        vec![five],
        vec![zero],
        vec![two, zero],
        vec![fv],
        top_num(ctx, &mut heap, s1f),
    ];
    agrees_on_all(ctx, &mut heap, &[row], &[rows], &[false], s1);
}

#[test]
fn a_supplied_amount_reads_the_size_of_its_unit() {
    let mut e = Exprs::new();
    let size = e.intern(Node::Number(rationals::from_i64(100)));
    let given = e.intern(Node::Given(0, None));
    let dim = Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, 1)])));
    let p = prepared(
        e,
        vec![unit_definition(vec![member(0, dim, given)], size)],
        vec![MeasureDecl::Own],
    );
    let mut request = Request::new();
    let mut heap = Heap::new();
    let key = path_push(&mut heap, 0, Seg::Label(0));
    let factor = crate::eval::request::ReqFactor {
        path: 0,
        measure: 0,
        unit: 0,
        exponent: 1,
    };
    let value = request.add(ReqVal::Amount(rationals::from_i64(3), vec![factor]));
    request.supply(key, value);
    let ctx = Ctx::new(&p, &request);
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(0));
    let sf = make_frame(&mut heap, root, None);
    let s = Place {
        frame: sf,
        expr: ctx.size_of_expr(0, 0),
    };
    let two = num(&mut heap, 2);
    let five = num(&mut heap, 5);
    let fv = fin(ctx, &mut heap, f);
    let sizes = vec![
        Vec::new(),
        vec![two],
        vec![two, five],
        vec![fv],
        top_num(ctx, &mut heap, f),
    ];
    agrees_on_all(
        ctx,
        &mut heap,
        &[s],
        &[sizes],
        &[false],
        Place {
            frame: f,
            expr: given,
        },
    );

    // Equal ranks reject the supplied unit. A higher member rank permits its size read.
    let ranked = super::super::tests::planned(p.program, &[(0, 0, 5)]);
    let ctx = Ctx::new(&ranked, &request);
    crate::eval::storage::Reservations::check_prefixes(|host| {
        let mut branch = Heap::new();
        assert_eq!(path_push(&mut branch, 0, Seg::Label(0)), key);
        let row = make_instance(&mut branch, 0, 0, Vec::new());
        let target = Place {
            frame: make_frame(&mut branch, row, Some(0)),
            expr: given,
        };
        let size_place = Place {
            frame: make_frame(&mut branch, row, None),
            expr: s.expr,
        };
        let mut reps = ReadReps::with_followed(followed_at(ctx, &mut branch, target));
        let scale = num(&mut branch, 2);
        reps.give(size_place, Rep::of_outcome(&branch, scale));
        let mut more = Vec::new();
        let look = super::Look { ctx, reps: &reps };
        let fixed = &reps.followed.met;
        let found = match super::try_search(
            &mut branch,
            look,
            target,
            super::Mode::Pass,
            fixed,
            &mut more,
            host,
        ) {
            Err(Halt::Stop(reason)) => return Err(reason),
            Err(Halt::Need(_)) => panic!("BUG: search has the size of the named unit"),
            Ok(result) => result,
        };
        assert!(more.is_empty());
        assert_eq!(found.reads.len(), 1);
        assert_eq!(
            (found.reads[0].frame, found.reads[0].expr),
            (size_place.frame, size_place.expr)
        );
        let Ok(direct) = super::try_search(
            &mut branch,
            look,
            target,
            super::Mode::Pass,
            fixed,
            &mut more,
            &mut super::Direct,
        ) else {
            panic!("BUG: the size search completed");
        };
        assert!(Rep::same(&found.rep, &direct.rep));
        Ok(())
    });
}

#[test]
fn supplied_and_open_reads_outcomes() {
    let mut e = Exprs::new();
    let rows = e.intern(Node::Given(0, None));
    let n = e.intern(Node::Given(1, None));
    let p = prepared(
        e,
        vec![
            plain(vec![
                member(0, Ty::List(Elem::Row(1)), rows),
                member(1, num_ty(), n),
            ]),
            plain(Vec::new()),
        ],
        Vec::new(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let place = member_place(&mut heap, root, 0, rows);
    let out = supplied_outcomes(ctx, &mut heap, place, true, &mut super::Direct).unwrap();
    crate::eval::storage::Reservations::check_prefixes(|host| {
        let mut checked = Heap::new();
        let receiver = make_instance(&mut checked, 0, 0, Vec::new());
        let target = member_place(&mut checked, receiver, 0, rows);
        let outcomes = supplied_outcomes(ctx, &mut checked, target, true, host)?;
        assert!(matches!(
            (outcomes.as_slice(), out.as_slice()),
            ([Outcome::Violation(x), Outcome::Val(a)], [Outcome::Violation(y), Outcome::Val(b)])
                if x == y && a == b
        ));
        assert_eq!(checked.cells.len(), heap.cells.len());
        Ok(())
    });
    assert_eq!(out.len(), 2);
    assert!(matches!(out[0], Outcome::Violation(_)));
    let key = path_push(&mut heap, 0, Seg::Label(0));
    let path = row_path(&mut heap);
    let row = make_instance(&mut heap, 1, path, Vec::new());
    let v = value_inst(&mut heap, row);
    let t = thunk_ready(&mut heap, v);
    let list = value_list(&mut heap, vec![t]);
    assert!(matches!(out[1], Outcome::Val(x) if x == list));
    // a number: only the violation shape
    let np = member_place(&mut heap, root, 1, n);
    let out = supplied_outcomes(ctx, &mut heap, np, true, &mut super::Direct).unwrap();
    assert_eq!(out.len(), 1);
    let o = open_reads_outcome(ctx, &mut heap, np).expect("no argument binds it");
    assert!(
        matches!(o, Outcome::Violation(x) if matches!(out[0], Outcome::Violation(y) if x == y))
    );
    // a given that an argument binds has neither
    let one = value_of(num(&mut heap, 1));
    let a = thunk_ready(&mut heap, one);
    let bound = make_instance(&mut heap, 0, key, vec![Arg { label: 1, thunk: a }]);
    let bp = member_place(&mut heap, bound, 1, n);
    assert!(
        supplied_outcomes(ctx, &mut heap, bp, true, &mut super::Direct)
            .unwrap()
            .is_empty()
    );
    assert!(open_reads_outcome(ctx, &mut heap, bp).is_none());
    assert!(matches!(heap.cells[list], Cell::List(_)));
}

/// One way an element of `unique` or `index` may be read on its own (`KeysW`): its outcomes (the
/// instance and its key, or a violation) and the places read.
struct KeyOption {
    os: Vec<Outcome>,
    reads: Vec<Place>,
}

/// The options of one element: each outcome its thunk may have, and for an instance each outcome
/// of each key place, chosen apart.
fn key_options(ctx: Ctx, heap: &mut Heap, world: &World, t: usize) -> Vec<KeyOption> {
    let mut bases: Vec<(Outcome, Vec<Place>)> = Vec::new();
    match heap.cells[t] {
        Cell::Ready(x) => bases.push((Outcome::Val(x), Vec::new())),
        Cell::Pending(e, fr) => {
            let p = Place { frame: fr, expr: e };
            let set = set_of(world, p);
            let mut i = 0;
            while i < set.len() {
                bases.push((set[i], vec![p]));
                i += 1;
            }
        }
        _ => panic!("a thunk"),
    }
    let mut out = Vec::new();
    let mut b = 0;
    while b < bases.len() {
        let (o, reads) = (bases[b].0, bases[b].1.clone());
        match o {
            Outcome::Violation(_) => out.push(KeyOption { os: vec![o], reads }),
            Outcome::Val(x) => {
                if let Some(j) = instance_of_value(heap, x) {
                    let len = key_len(ctx, heap, j);
                    let mut qs = Vec::new();
                    let mut sets = Vec::new();
                    let mut m = 0;
                    while m < len {
                        let q = key_place(ctx, heap, j, m);
                        qs.push(q);
                        sets.push(set_of(world, q));
                        m += 1;
                    }
                    let mut complete = true;
                    let mut m = 0;
                    while m < sets.len() {
                        complete = complete && !sets[m].is_empty();
                        m += 1;
                    }
                    let mut pick = vec![0usize; sets.len()];
                    let mut more = complete;
                    while more {
                        let mut os = vec![o];
                        let mut m = 0;
                        while m < sets.len() {
                            os.push(sets[m][pick[m]]);
                            m += 1;
                        }
                        let mut rs = reads.clone();
                        rs.extend_from_slice(&qs);
                        out.push(KeyOption { os, reads: rs });
                        more = false;
                        let mut m = 0;
                        while !more && m < pick.len() {
                            if pick[m] + 1 < sets[m].len() {
                                pick[m] += 1;
                                more = true;
                            } else {
                                pick[m] = 0;
                                m += 1;
                            }
                        }
                    }
                }
            }
        }
        b += 1;
    }
    out
}

/// `AStep.keys` by brute force: every list the list place may be, every element and every key
/// place read on its own (`KeysW`), and `strict` with `keyedOut`.
fn brute_keys(ctx: Ctx, heap: &mut Heap, world: &World, place: Place, rho: Place) -> AResult {
    let index = matches!(&ctx.program.exprs.nodes[place.expr], Node::Index(_));
    let mut rep = Rep::empty();
    let mut reads: Vec<Place> = Vec::new();
    let lists = set_of(world, rho);
    let mut li = 0;
    while li < lists.len() {
        if let Outcome::Val(v) = lists[li] {
            let n = list_len(heap, v).expect("a list");
            let mut options = Vec::new();
            let mut every = true;
            let mut k = 0;
            while k < n {
                let t = element(heap, v, k);
                let o = key_options(ctx, heap, world, t);
                every = every && !o.is_empty();
                options.push(o);
                k += 1;
            }
            let mut pick = vec![0usize; n];
            let mut more = every;
            while more {
                let mut os = Vec::new();
                if !contains(&reads, rho) {
                    reads.push(rho);
                }
                let mut k = 0;
                while k < n {
                    let opt = &options[k][pick[k]];
                    os.extend_from_slice(&opt.os);
                    let mut r = 0;
                    while r < opt.reads.len() {
                        if !contains(&reads, opt.reads[r]) {
                            reads.push(opt.reads[r]);
                        }
                        r += 1;
                    }
                    k += 1;
                }
                let o = match strict(heap, &os) {
                    Strict::Violation(o) => o,
                    Strict::Values(vs) => {
                        keyed_out(ctx, heap, place.frame, index, &vs).expect("a table of rows")
                    }
                };
                rep = Rep::add(heap, &rep, o);
                more = false;
                let mut k = 0;
                while !more && k < n {
                    if pick[k] + 1 < options[k].len() {
                        pick[k] += 1;
                        more = true;
                    } else {
                        pick[k] = 0;
                        k += 1;
                    }
                }
            }
        }
        li += 1;
    }
    AResult { rep, reads }
}

/// A program of list operators over the list `l`, with a body `b` in the frame of each element,
/// and the operand `n` of `top`; the pending elements are the names `x1`, `x2`, `x3`.
struct ListOps {
    p: Prepared,
    l: usize,
    l2: usize,
    b: usize,
    n: usize,
    x: [usize; 3],
    ops: Vec<usize>,
}

fn list_ops() -> ListOps {
    let mut e = Exprs::new();
    let l = e.intern(Node::Name(0));
    let l2 = e.intern(Node::Name(1));
    let b = e.intern(Node::Name(2));
    let n = e.intern(Node::Name(3));
    let x = [
        e.intern(Node::Name(10)),
        e.intern(Node::Name(11)),
        e.intern(Node::Name(12)),
    ];
    let ops = vec![
        e.intern(Node::Map(l, b)),
        e.intern(Node::Filter(l, b)),
        e.intern(Node::Sort(l, b, Direction::Asc)),
        e.intern(Node::Find(l, b)),
        e.intern(Node::Any(l, b)),
        e.intern(Node::All(l, b)),
        e.intern(Node::Sum(l, b, Elem::Number)),
        e.intern(Node::Product(l, b)),
        e.intern(Node::Top(l, n)),
        e.intern(Node::First(l)),
        e.intern(Node::Last(l)),
        e.intern(Node::Append(l, l)),
        e.intern(Node::Append(l, l2)),
    ];
    let p = prepared(e, vec![plain(vec![member(0, num_ty(), l)])], Vec::new());
    ListOps {
        p,
        l,
        l2,
        b,
        n,
        x,
        ops,
    }
}

/// The places of the body in the frames of the elements of a list, for an operator.
fn body_places(heap: &mut Heap, f: usize, op: usize, list: usize, body: usize) -> Vec<Place> {
    let n = list_len(heap, list).expect("a list");
    let mut ps = Vec::new();
    let mut k = 0;
    while k < n {
        let t = element(heap, list, k);
        ps.push(element_place(heap, op, f, t, k + 1, body));
        k += 1;
    }
    ps
}

/// Sets of a condition: none, each boolean, a final violation, a `present` one, both booleans
/// (`Top`).
fn cond_sets(ctx: Ctx, heap: &mut Heap, f: usize) -> Vec<Vec<Outcome>> {
    let t = boolean(heap, true);
    let fl = boolean(heap, false);
    vec![
        Vec::new(),
        vec![t],
        vec![fl],
        vec![fin(ctx, heap, f)],
        vec![present(ctx, heap, f)],
        vec![t, fl],
    ]
}

/// Sets of a number: none, one, another, a final violation, a number and a final violation
/// (`Top`), every class.
fn num_sets(ctx: Ctx, heap: &mut Heap, f: usize) -> Vec<Vec<Outcome>> {
    let one = num(heap, 1);
    let five = num(heap, 5);
    let fv = fin(ctx, heap, f);
    vec![
        Vec::new(),
        vec![one],
        vec![five],
        vec![fv],
        vec![one, fv],
        top_num(ctx, heap, f),
    ]
}

#[test]
fn operators_with_a_body_over_each_list() {
    let lo = list_ops();
    let request = Request::new();
    let ctx = Ctx::new(&lo.p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(0));
    let rho = Place {
        frame: f,
        expr: lo.l,
    };
    let one = num(&mut heap, 1);
    let two = num(&mut heap, 2);
    let r1 = thunk_ready(&mut heap, value_of(one));
    let r2 = thunk_ready(&mut heap, value_of(two));
    let pair = Outcome::Val(value_list(&mut heap, vec![r1, r2]));
    let p1 = thunk_pending(&mut heap, lo.x[0], f);
    let p2 = thunk_pending(&mut heap, lo.x[1], f);
    let p3 = thunk_pending(&mut heap, lo.x[2], f);
    let pending = Outcome::Val(value_list(&mut heap, vec![p1, p2]));
    let three = Outcome::Val(value_list(&mut heap, vec![p1, p2, p3]));
    let empty = Outcome::Val(value_list(&mut heap, Vec::new()));
    let fv = fin(ctx, &mut heap, f);
    let pv = present(ctx, &mut heap, f);
    let conds = cond_sets(ctx, &mut heap, f);
    let nums = num_sets(ctx, &mut heap, f);
    let mut count = 0;
    // filter, sort, sum, product: every element read, strict
    let mut i = 1;
    while i < 8 {
        let op = lo.ops[i];
        if i == 3 || i == 4 || i == 5 {
            i += 1;
            continue;
        }
        let at = Place { frame: f, expr: op };
        let bodies = if i == 1 { &conds } else { &nums };
        let qs = body_places(&mut heap, f, op, value_of(pair), lo.b);
        let lists = vec![vec![pair], vec![pair, fv], vec![fv]];
        let places = [rho, qs[0], qs[1]];
        let all = [lists, bodies.clone(), bodies.clone()];
        count += agrees_on_all_checked(
            ctx,
            &mut heap,
            &places,
            &all,
            &[false, i == 1, i == 1],
            at,
            Check::Blocked(rho),
        );
        // the empty list, and a list that is `Top`: no rule (`hc`)
        let mut w = World::new();
        w.set(rho, vec![empty]);
        agrees_checked(ctx, &mut heap, &w, at, Check::Blocked(rho));
        let mut w = World::new();
        w.set(rho, vec![pv, fv]);
        let r = agrees_checked(ctx, &mut heap, &w, at, Check::Blocked(rho));
        assert!(r.rep.is_empty() && r.reads.is_empty());
        i += 1;
    }
    // any and all over three conditions: a prefix is read, in runs that complete
    let mut i = 4;
    while i < 6 {
        let at = Place {
            frame: f,
            expr: lo.ops[i],
        };
        let qs = body_places(&mut heap, f, lo.ops[i], value_of(three), lo.b);
        let places = [rho, qs[0], qs[1], qs[2]];
        let all = [
            vec![vec![three], vec![three, fv]],
            conds.clone(),
            conds.clone(),
            conds.clone(),
        ];
        count += agrees_on_all_checked(
            ctx,
            &mut heap,
            &places,
            &all,
            &[false, true, true, true],
            at,
            Check::Blocked(rho),
        );
        let mut w = World::new();
        w.set(rho, vec![empty]);
        agrees_checked(ctx, &mut heap, &w, at, Check::Blocked(rho));
        let mut w = World::new();
        w.set(rho, vec![pv]);
        agrees_checked(ctx, &mut heap, &w, at, Check::Blocked(rho));
        i += 1;
    }
    // find: a prefix of conditions, the element found read on its own, or no match
    let at = Place {
        frame: f,
        expr: lo.ops[3],
    };
    let qs = body_places(&mut heap, f, lo.ops[3], value_of(pending), lo.b);
    let e1 = Place {
        frame: f,
        expr: lo.x[0],
    };
    let e2 = Place {
        frame: f,
        expr: lo.x[1],
    };
    let five = num(&mut heap, 5);
    let elems = vec![Vec::new(), vec![five], top_num(ctx, &mut heap, f)];
    let find_conds = vec![
        Vec::new(),
        conds[1].clone(),
        conds[2].clone(),
        conds[3].clone(),
        conds[5].clone(),
    ];
    let places = [rho, qs[0], qs[1], e1, e2];
    let all = [
        vec![vec![pending], vec![pending, fv]],
        find_conds.clone(),
        find_conds.clone(),
        elems.clone(),
        elems.clone(),
    ];
    count += agrees_on_all_checked(
        ctx,
        &mut heap,
        &places,
        &all,
        &[false, true, true, false, false],
        at,
        Check::Blocked(rho),
    );
    // find over ready elements
    let qs = body_places(&mut heap, f, lo.ops[3], value_of(pair), lo.b);
    let places = [rho, qs[0], qs[1]];
    let all = [
        vec![vec![pair], vec![empty], vec![pv]],
        conds.clone(),
        conds.clone(),
    ];
    count += agrees_on_all_checked(
        ctx,
        &mut heap,
        &places,
        &all,
        &[false, true, true],
        at,
        Check::Blocked(rho),
    );
    // map: the list of the bodies, over each list
    let at = Place {
        frame: f,
        expr: lo.ops[0],
    };
    let places = [rho];
    let all = [vec![
        Vec::new(),
        vec![pair],
        vec![pair, pending],
        vec![fv],
        vec![pv],
        vec![empty, fv],
    ]];
    count += agrees_on_all_checked(
        ctx,
        &mut heap,
        &places,
        &all,
        &[false],
        at,
        Check::Blocked(rho),
    );
    assert_eq!(
        count,
        4 * 3 * 36 + 2 * 2 * 216 + 2 * 5 * 5 * 3 * 3 + 3 * 36 + 6
    );
}

/// `sort` gives its list and reads the list and the key of every element.
#[test]
fn a_sort_reads_its_list_and_its_keys() {
    let mut e = Exprs::new();
    let l = e.intern(Node::Name(0));
    let b = e.intern(Node::Name(2));
    let x = [e.intern(Node::Name(10)), e.intern(Node::Name(11))];
    let sorted = e.intern(Node::Sort(l, b, Direction::Asc));
    let p = prepared(e, vec![plain(vec![member(0, num_ty(), l)])], Vec::new());
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(0));
    let rho = Place { frame: f, expr: l };
    let one = num(&mut heap, 1);
    let p1 = thunk_pending(&mut heap, x[0], f);
    let p2 = thunk_pending(&mut heap, x[1], f);
    let pending = Outcome::Val(value_list(&mut heap, vec![p1, p2]));
    let at = Place {
        frame: f,
        expr: sorted,
    };
    let qs = body_places(&mut heap, f, sorted, value_of(pending), b);
    let mut w = World::new();
    w.set(rho, vec![pending]);
    w.set(qs[0], vec![one]);
    w.set(qs[1], vec![one]);
    let r = agrees(ctx, &mut heap, &w, at);
    assert!(!r.rep.is_empty() && same_reads(&r.reads, &[rho, qs[0], qs[1]]));
}

#[test]
fn top_first_last_and_append() {
    let lo = list_ops();
    let request = Request::new();
    let ctx = Ctx::new(&lo.p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(0));
    let rho = Place {
        frame: f,
        expr: lo.l,
    };
    let rho2 = Place {
        frame: f,
        expr: lo.l2,
    };
    let one = num(&mut heap, 1);
    let two = num(&mut heap, 2);
    let r1 = thunk_ready(&mut heap, value_of(one));
    let r2 = thunk_ready(&mut heap, value_of(two));
    let pair = Outcome::Val(value_list(&mut heap, vec![r1, r2]));
    let p1 = thunk_pending(&mut heap, lo.x[0], f);
    let p2 = thunk_pending(&mut heap, lo.x[1], f);
    let pending = Outcome::Val(value_list(&mut heap, vec![p1, p2]));
    let empty = Outcome::Val(value_list(&mut heap, Vec::new()));
    let fv = fin(ctx, &mut heap, f);
    let pv = present(ctx, &mut heap, f);
    let lists = vec![
        Vec::new(),
        vec![pair],
        vec![pending],
        vec![empty],
        vec![pair, pending],
        vec![pending, empty, fv],
        vec![pv],
        vec![pv, fv],
    ];
    let e1 = Place {
        frame: f,
        expr: lo.x[0],
    };
    let e2 = Place {
        frame: f,
        expr: lo.x[1],
    };
    let (_, j1) = inst(&mut heap, 0, 1);
    let five = num(&mut heap, 5);
    let elems = vec![
        Vec::new(),
        vec![five],
        vec![j1],
        vec![fv],
        top_num(ctx, &mut heap, f),
    ];
    let mut count = 0;
    // first and last: the step, and the end element read on its own
    let mut i = 9;
    while i < 11 {
        let at = Place {
            frame: f,
            expr: lo.ops[i],
        };
        let places = [rho, e1, e2];
        let all = [lists.clone(), elems.clone(), elems.clone()];
        count += agrees_on_all(ctx, &mut heap, &places, &all, &[false, false, false], at);
        i += 1;
    }
    // first of a list that is `Top`: `Top`, reading the list
    let mut w = World::new();
    w.set(rho, vec![pv]);
    let r = agrees(
        ctx,
        &mut heap,
        &w,
        Place {
            frame: f,
            expr: lo.ops[9],
        },
    );
    assert!(r.rep.is_top() && r.reads.len() == 1);
    // top: strict over the list and the count
    let three = num(&mut heap, 3);
    let counts = vec![Vec::new(), vec![one], vec![three], vec![fv], vec![pv]];
    let places = [
        rho,
        Place {
            frame: f,
            expr: lo.n,
        },
    ];
    let all = [lists.clone(), counts];
    count += agrees_on_all(
        ctx,
        &mut heap,
        &places,
        &all,
        &[false, false],
        Place {
            frame: f,
            expr: lo.ops[8],
        },
    );
    // append a a: one place read twice has one list, never two different ones joined
    let at = Place {
        frame: f,
        expr: lo.ops[11],
    };
    count += agrees_on_all(
        ctx,
        &mut heap,
        &[rho],
        std::slice::from_ref(&lists),
        &[false],
        at,
    );
    let mut w = World::new();
    w.set(rho, vec![pair, pending]);
    let r = agrees(ctx, &mut heap, &w, at);
    match &r.rep {
        Rep::Plain(false, parts) => assert_eq!(parts.lists.len(), 2),
        other => panic!("two lists, not {}", show(other)),
    }
    // append a b
    let at = Place {
        frame: f,
        expr: lo.ops[12],
    };
    let all = [lists.clone(), lists.clone()];
    count += agrees_on_all(ctx, &mut heap, &[rho, rho2], &all, &[false, false], at);
    assert_eq!(count, 2 * 8 * 25 + 8 * 5 + 8 + 64);
}

/// A program with `unique` and `index` over the list `l`, of instances of the definition 1, whose
/// key is its member 0, and `lookup` in the tables `t` (one key) and `t2` (two keys, the
/// definition 2) by the key `k`, once and twice.
struct KeyedOps {
    p: Prepared,
    l: usize,
    x: [usize; 2],
    unique: usize,
    index: usize,
    t: usize,
    t2: usize,
    k: usize,
    lookup: usize,
    lookup2: usize,
}

fn keyed_ops() -> KeyedOps {
    let mut e = Exprs::new();
    let l = e.intern(Node::Name(0));
    let x = [e.intern(Node::Name(10)), e.intern(Node::Name(11))];
    let key0 = e.intern(Node::Name(20));
    let key1 = e.intern(Node::Name(21));
    let unique = e.intern(Node::Unique(l));
    let index = e.intern(Node::Index(l));
    let t = e.intern(Node::Name(30));
    let t2 = e.intern(Node::Name(31));
    let k = e.intern(Node::Name(32));
    let lookup = e.intern(Node::Lookup(t, vec![k]));
    let lookup2 = e.intern(Node::Lookup(t2, vec![k, k]));
    let one_key = Definition {
        members: vec![member(0, num_ty(), key0)],
        key: vec![0],
        tables: Vec::new(),
    };
    let two_keys = Definition {
        members: vec![member(0, num_ty(), key0), member(1, num_ty(), key1)],
        key: vec![0, 1],
        tables: Vec::new(),
    };
    let p = prepared(
        e,
        vec![plain(vec![member(0, num_ty(), l)]), one_key, two_keys],
        Vec::new(),
    );
    KeyedOps {
        p,
        l,
        x,
        unique,
        index,
        t,
        t2,
        k,
        lookup,
        lookup2,
    }
}

#[test]
fn unique_and_index_read_each_element_on_its_own() {
    let ko = keyed_ops();
    let request = Request::new();
    let ctx = Ctx::new(&ko.p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(0));
    let rho = Place {
        frame: f,
        expr: ko.l,
    };
    let (i1, j1) = inst(&mut heap, 1, 1);
    let (i2, j2) = inst(&mut heap, 1, 2);
    let q1 = key_place(ctx, &mut heap, i1, 0);
    let q2 = key_place(ctx, &mut heap, i2, 0);
    let rj1 = thunk_ready(&mut heap, value_of(j1));
    let rj2 = thunk_ready(&mut heap, value_of(j2));
    let both = Outcome::Val(value_list(&mut heap, vec![rj1, rj2]));
    // two occurrences of one instance: one key place, read by each element
    let twice = Outcome::Val(value_list(&mut heap, vec![rj1, rj1]));
    let p1 = thunk_pending(&mut heap, ko.x[0], f);
    let p2 = thunk_pending(&mut heap, ko.x[1], f);
    let pending = Outcome::Val(value_list(&mut heap, vec![p1, p2]));
    let fv = fin(ctx, &mut heap, f);
    let pv = present(ctx, &mut heap, f);
    let two = num(&mut heap, 2);
    let three = num(&mut heap, 3);
    let keys = vec![
        Vec::new(),
        vec![two],
        vec![three],
        vec![fv],
        vec![two, fv],
        top_num(ctx, &mut heap, f),
    ];
    // a place that may have no `present` source has at most one outcome (`pinned_unique`), so every
    // set here has one, or a `present` source
    let mut count = 0;
    let ops = [ko.unique, ko.index];
    let mut o = 0;
    while o < ops.len() {
        let at = Place {
            frame: f,
            expr: ops[o],
        };
        let lists = vec![
            Vec::new(),
            vec![both],
            vec![twice],
            vec![fv],
            vec![pv],
            vec![fv, pv],
        ];
        let places = [rho, q1, q2];
        let all = [lists, keys.clone(), keys.clone()];
        count += agrees_on_all_checked(
            ctx,
            &mut heap,
            &places,
            &all,
            &[false, false, false],
            at,
            Check::Keys(rho),
        );
        // elements that are pending: each may be an instance or a violation
        let e1 = Place {
            frame: f,
            expr: ko.x[0],
        };
        let e2 = Place {
            frame: f,
            expr: ko.x[1],
        };
        let elems = vec![
            Vec::new(),
            vec![j1],
            vec![fv],
            vec![j1, pv],
            vec![j1, j2, pv],
            vec![j2, fv, pv],
            vec![pv],
        ];
        let few = vec![vec![two], vec![three], vec![fv], top_num(ctx, &mut heap, f)];
        let places = [rho, e1, e2, q1, q2];
        let all = [vec![vec![pending]], elems.clone(), elems, few.clone(), few];
        count += agrees_on_all_checked(
            ctx,
            &mut heap,
            &places,
            &all,
            &[false, false, false, false, false],
            at,
            Check::Keys(rho),
        );
        o += 1;
    }
    assert_eq!(count, 2 * (6 * 36 + 49 * 16));
}

#[test]
fn lookup_with_a_top_key_gives_the_rows_one_scalar_may_match() {
    let ko = keyed_ops();
    let request = Request::new();
    let ctx = Ctx::new(&ko.p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(0));
    let two = num(&mut heap, 2);
    let three = num(&mut heap, 3);
    let five = num(&mut heap, 5);
    // a table of two rows with the keys 2 and 3, and one of two rows with the keys (2, 2), (2, 3)
    let (_, j1) = inst(&mut heap, 1, 1);
    let (_, j2) = inst(&mut heap, 1, 2);
    let vs = [value_of(j1), value_of(two), value_of(j2), value_of(three)];
    let table = keyed_out(ctx, &mut heap, f, true, &vs).expect("a table");
    let (_, j3) = inst(&mut heap, 2, 3);
    let (_, j4) = inst(&mut heap, 2, 4);
    let vs = [
        value_of(j3),
        value_of(two),
        value_of(two),
        value_of(j4),
        value_of(two),
        value_of(three),
    ];
    let table2 = keyed_out(ctx, &mut heap, f, true, &vs).expect("a table");
    assert!(matches!(table, Outcome::Val(_)) && matches!(table2, Outcome::Val(_)));
    let fv = fin(ctx, &mut heap, f);
    let pv = present(ctx, &mut heap, f);
    // the witnesses of a `Top` key are the numbers 2 and 3, which reach every row a scalar may match
    let keys = vec![
        Vec::new(),
        vec![two],
        vec![five],
        vec![fv],
        vec![two, three, fv],
        top_num(ctx, &mut heap, f),
    ];
    let kp = Place {
        frame: f,
        expr: ko.k,
    };
    let mut count = 0;
    let tp = Place {
        frame: f,
        expr: ko.t,
    };
    let tables = vec![Vec::new(), vec![table], vec![fv], vec![table, fv], vec![pv]];
    count += agrees_on_all(
        ctx,
        &mut heap,
        &[tp, kp],
        &[tables, keys.clone()],
        &[false, false],
        Place {
            frame: f,
            expr: ko.lookup,
        },
    );
    // one key place read at two positions has one scalar: (2, 3) is never matched
    let tp2 = Place {
        frame: f,
        expr: ko.t2,
    };
    let tables2 = vec![vec![table2], vec![table2, fv], vec![pv]];
    count += agrees_on_all(
        ctx,
        &mut heap,
        &[tp2, kp],
        &[tables2, keys.clone()],
        &[false, false],
        Place {
            frame: f,
            expr: ko.lookup2,
        },
    );
    let mut w = World::new();
    w.set(tp2, vec![table2]);
    w.set(kp, top_num(ctx, &mut heap, f));
    let r = agrees(
        ctx,
        &mut heap,
        &w,
        Place {
            frame: f,
            expr: ko.lookup2,
        },
    );
    match &r.rep {
        Rep::Top(parts) => assert!(parts.insts.len() == 1 && parts.insts.contains(value_of(j3))),
        other => panic!("Top with the row (2, 2), not {}", show(other)),
    }
    assert_eq!(count, 5 * 6 + 3 * 6);
}

/// The abstract step of a place with partial sets: its result, or the place it needs, and `more`.
fn step_partial(
    ctx: Ctx,
    heap: &mut Heap,
    world: &World,
    place: Place,
) -> (Result<AResult, Halt>, Vec<Place>) {
    let reps = world.reps(heap);
    let mut more = Vec::new();
    let r = abstract_step(ctx, heap, &reps, place, &mut more);
    (r, more)
}

/// Asserts the step gives nothing and reads nothing, needing no place.
fn gives_nothing(r: (Result<AResult, Halt>, Vec<Place>)) {
    match r {
        (Ok(a), more) => assert!(a.rep.is_empty() && a.reads.is_empty() && more.is_empty()),
        (Err(Halt::Need(p)), _) => panic!(
            "a strict rule needs no place after an empty set, not ({}, {})",
            p.frame, p.expr
        ),
        (Err(Halt::Stop(_)), _) => panic!("a small world has room"),
    }
}

#[test]
fn a_strict_rule_needs_no_place_after_an_empty_set() {
    // folded operands: `x` has no outcome, so `y` is never read
    let mut e = Exprs::new();
    let x = e.intern(Node::Name(0));
    let y = e.intern(Node::Name(1));
    let add = e.intern(Node::Prim(Op::Add, vec![x, y]));
    let p = prepared(e, vec![plain(vec![member(0, num_ty(), add)])], Vec::new());
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(0));
    let mut w = World::new();
    w.set(Place { frame: f, expr: x }, Vec::new());
    gives_nothing(step_partial(
        ctx,
        &mut heap,
        &w,
        Place {
            frame: f,
            expr: add,
        },
    ));

    // elementwise: the key of the first element has no outcome, so the second is never read
    let lo = list_ops();
    let ctx = Ctx::new(&lo.p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(0));
    let sorted = lo.ops[2];
    let p1 = thunk_pending(&mut heap, lo.x[0], f);
    let p2 = thunk_pending(&mut heap, lo.x[1], f);
    let pending = Outcome::Val(value_list(&mut heap, vec![p1, p2]));
    let qs = body_places(&mut heap, f, sorted, value_of(pending), lo.b);
    let mut w = World::new();
    w.set(
        Place {
            frame: f,
            expr: lo.l,
        },
        vec![pending],
    );
    w.set(qs[0], Vec::new());
    gives_nothing(step_partial(
        ctx,
        &mut heap,
        &w,
        Place {
            frame: f,
            expr: sorted,
        },
    ));

    let ko = keyed_ops();
    let ctx = Ctx::new(&ko.p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let f = make_frame(&mut heap, root, Some(0));
    // unique: the key of the first element has no outcome, so the key of the second is never read
    let (i1, j1) = inst(&mut heap, 1, 1);
    let (_, j2) = inst(&mut heap, 1, 2);
    let q1 = key_place(ctx, &mut heap, i1, 0);
    let rj1 = thunk_ready(&mut heap, value_of(j1));
    let rj2 = thunk_ready(&mut heap, value_of(j2));
    let both = Outcome::Val(value_list(&mut heap, vec![rj1, rj2]));
    let rho = Place {
        frame: f,
        expr: ko.l,
    };
    let mut w = World::new();
    w.set(rho, vec![both]);
    w.set(q1, Vec::new());
    gives_nothing(step_partial(
        ctx,
        &mut heap,
        &w,
        Place {
            frame: f,
            expr: ko.unique,
        },
    ));
    // unique: the first key of an instance has no outcome, so its second key is never read
    let (i3, j3) = inst(&mut heap, 2, 3);
    let q3 = key_place(ctx, &mut heap, i3, 0);
    let rj3 = thunk_ready(&mut heap, value_of(j3));
    let one = Outcome::Val(value_list(&mut heap, vec![rj3]));
    let mut w = World::new();
    w.set(rho, vec![one]);
    w.set(q3, Vec::new());
    gives_nothing(step_partial(
        ctx,
        &mut heap,
        &w,
        Place {
            frame: f,
            expr: ko.unique,
        },
    ));
    // lookup: the table has no outcome, so the key is never read
    let mut w = World::new();
    w.set(
        Place {
            frame: f,
            expr: ko.t,
        },
        Vec::new(),
    );
    gives_nothing(step_partial(
        ctx,
        &mut heap,
        &w,
        Place {
            frame: f,
            expr: ko.lookup,
        },
    ));
}

#[test]
fn gathered_reads_keep_the_first_occurrence_across_growth() {
    use crate::eval::storage::Reservations;

    let mut places = Vec::new();
    for expr in 0..64 {
        places.push(Place { frame: 3, expr });
        places.push(Place { frame: 5, expr });
    }
    let gathered = Reservations::check_prefixes(|host| {
        let mut gathered = super::Gathered::try_new(host)?;
        gathered.try_read(places[0], host)?;
        super::lists::try_read_places(&mut gathered, &places, host)?;
        super::lists::try_read_places(&mut gathered, &places, host)?;
        Ok(gathered)
    });
    let reads = gathered
        .reads
        .iter()
        .map(|p| (p.frame, p.expr))
        .collect::<Vec<_>>();
    let expected = places.iter().map(|p| (p.frame, p.expr)).collect::<Vec<_>>();
    assert_eq!(reads, expected);
    assert!(!gathered.any);
    assert!(gathered.rep.is_empty());
}

#[test]
fn lookup_key_positions_keep_one_place_per_expression_across_growth() {
    use crate::eval::storage::Reservations;

    let expressions = [7, 9, 7, 5, 6, 9, 3, 5, 1, 2, 4, 8, 3, 7];
    let (places, positions) =
        Reservations::check_prefixes(|host| super::lists::lookup_keys(11, &expressions, host));
    let distinct = places.iter().map(|p| (p.frame, p.expr)).collect::<Vec<_>>();
    assert_eq!(distinct, [7, 9, 5, 6, 3, 1, 2, 4, 8].map(|expr| (11, expr)));
    assert_eq!(positions, [0, 1, 0, 2, 3, 1, 4, 2, 5, 6, 7, 8, 4, 0]);
}

#[test]
fn lookup_candidates_reuse_instances_and_keep_first_encounter_order() {
    use crate::eval::query::table::Parts;
    use crate::eval::storage::Reservations;

    let ko = keyed_ops();
    let request = Request::new();
    let ctx = Ctx::new(&ko.p, &request);
    let mut heap = Heap::new();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let frame = make_frame(&mut heap, root, Some(0));
    let mut rows = Vec::new();
    let mut expected = Vec::new();
    for index in (1..=48).rev() {
        let (_, instance) = inst(&mut heap, 1, index);
        let id = value_of(instance);
        rows.push(id);
        rows.push(value_of(num(&mut heap, index as i64)));
        expected.push(id);
    }
    let table = value_of(keyed_out(ctx, &mut heap, frame, true, &rows).unwrap());
    let keys = [Rep::Top(Parts::empty())];
    let candidates = Reservations::check_prefixes(|host| {
        super::lists::lookup_candidates(&heap, &[0], &keys, &[table, table], host)
    });
    let Rep::Top(parts) = candidates else {
        panic!("BUG: lookup at a missing key must remain open");
    };
    assert_eq!(parts.insts.items, expected);
    assert!(parts.lists.is_empty());
    assert!(parts.other.is_empty());

    let source = Place { frame, expr: ko.t };
    let key = Place { frame, expr: ko.k };
    let place = Place {
        frame,
        expr: ko.lookup,
    };
    let mut reps = ReadReps::new();
    reps.give(source, Rep::of_outcome(&heap, Outcome::Val(table)));
    reps.give(key, Rep::Top(Parts::empty()));
    let look = super::Look { ctx, reps: &reps };
    let result = Reservations::check_prefixes(|host| {
        match super::lists::lookup_decision(ctx, &heap, look, place, host) {
            Ok(Some(answer)) => Ok(answer),
            Ok(None) => panic!("BUG: a missing key must use the candidate rows"),
            Err(Halt::Stop(reason)) => Err(reason),
            Err(Halt::Need(_)) => panic!("BUG: the table and key were both supplied"),
        }
    });
    let Rep::Top(selected) = result.rep else {
        panic!("BUG: a missing key must keep the lookup open");
    };
    assert_eq!(selected.insts.items, expected);
    assert!(selected.lists.is_empty());
    assert!(selected.other.is_empty());
    let reads = result
        .reads
        .iter()
        .map(|p| (p.frame, p.expr))
        .collect::<Vec<_>>();
    assert_eq!(reads, [(frame, ko.t), (frame, ko.k)]);
}

#[test]
fn lookup_keeps_the_same_reservation_history_from_key_decision_through_search() {
    use crate::eval::query::table::Parts;
    use crate::eval::storage::Reservations;

    let ko = keyed_ops();
    let request = Request::new();
    let ctx = Ctx::new(&ko.p, &request);
    for known in [false, true] {
        Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let root = make_instance(&mut heap, 0, 0, Vec::new());
            let frame = make_frame(&mut heap, root, Some(0));
            let at = |expr| Place { frame, expr };
            let mut rows = Vec::new();
            for index in 1..=12 {
                let (_, row) = inst(&mut heap, 1, index);
                rows.push(value_of(row));
                rows.push(value_of(num(&mut heap, index as i64)));
            }
            let table = keyed_out(ctx, &mut heap, frame, true, &rows).unwrap();
            let mut reps = ReadReps::new();
            reps.give(at(ko.t), Rep::of_outcome(&heap, table));
            let key = if known {
                Rep::Single(value_of(num(&mut heap, 7)))
            } else {
                Rep::Top(Parts::empty())
            };
            reps.give(at(ko.k), key);
            let mut more = vec![at(ko.lookup)];
            let result = match super::lists::try_lookup(
                ctx,
                &mut heap,
                super::Look { ctx, reps: &reps },
                at(ko.lookup),
                &mut more,
                host,
            ) {
                Ok(result) => result,
                Err(Halt::Stop(reason)) => return Err(reason),
                Err(Halt::Need(_)) => panic!("BUG: lookup has both operands"),
            };
            assert_eq!(more.iter().map(|p| p.expr).collect::<Vec<_>>(), [ko.lookup]);
            assert_eq!(
                result.reads.iter().map(|p| p.expr).collect::<Vec<_>>(),
                [ko.t, ko.k]
            );
            if known {
                let expected = Rep::of_outcome(&heap, Outcome::Val(rows[12]));
                assert!(Rep::same(&result.rep, &expected));
            } else {
                let Rep::Top(parts) = result.rep else {
                    panic!("BUG: a missing key must keep the lookup open");
                };
                assert_eq!(
                    parts.insts.items,
                    rows.iter().step_by(2).copied().collect::<Vec<_>>()
                );
            }
            Ok(())
        });
    }
}

#[test]
fn checked_read_table_preserves_first_encounter_order_through_growth() {
    crate::eval::storage::Reservations::check_prefixes(|host| {
        let mut table = ReadReps::try_with_followed(Followed::new(), host)?;
        for expr in (0..33).rev() {
            let p = Place { frame: 2, expr };
            let rep = Rep::Single(expr);
            table.try_give(p, rep, host)?;
        }
        for (i, p) in table.places.iter().enumerate() {
            assert_eq!(p.expr, 32 - i);
            assert!(matches!(table.rep(*p), Some(Rep::Single(id)) if *id == p.expr));
        }
        Ok(())
    });
}

#[test]
fn search_choices_resume_in_order_across_growth_and_refusals() {
    use crate::eval::storage::Reservations;

    Reservations::check_prefixes(|host| {
        let mut choices = super::Choices::new();
        let mut memo = Memo::try_with_capacity(0, host)?;
        for expr in 0..33 {
            let place = Place { frame: 2, expr };
            let options = [Outcome::Val(expr), Outcome::Val(expr + 100)];
            if let Err(reason) = choices.try_open(&mut memo, place, &options, host) {
                assert_eq!(memo.index_of(place), None);
                for previous in 0..expr {
                    assert_eq!(
                        memo.index_of(Place {
                            frame: 2,
                            expr: previous
                        }),
                        Some(previous)
                    );
                }
                return Err(reason);
            }
            assert_eq!(memo.index_of(place), Some(expr));
        }
        for expr in (0..33).rev() {
            let entries = memo.entries.as_ptr();
            let slots = memo.slots.as_ptr();
            assert!(choices.advance(&mut memo));
            assert_eq!(memo.entries.as_ptr(), entries);
            assert_eq!(memo.slots.as_ptr(), slots);
            for retained in 0..=expr {
                assert_eq!(
                    memo.index_of(Place {
                        frame: 2,
                        expr: retained
                    }),
                    Some(retained)
                );
            }
            let entry = memo.pop();
            assert_eq!(entry.place.frame, 2);
            assert_eq!(entry.place.expr, expr);
            assert!(matches!(entry.outcome, Outcome::Val(value) if value == expr + 100));
            memo.push(entry);
        }
        assert!(!choices.advance(&mut memo));
        assert!(choices.pool.is_empty());
        assert!(choices.places.is_empty());
        Ok(())
    });
}

#[test]
fn condition_witnesses_keep_the_missing_source_and_both_boolean_outcomes() {
    use super::{try_witnesses, Mode, Parts};
    use crate::eval::storage::Reservations;

    let mut exprs = Exprs::new();
    let expr = exprs.intern(Node::Given(0, None));
    let number = exprs.intern(Node::Given(1, None));
    let plan = prepared(
        exprs,
        vec![plain(vec![
            member(0, Ty::Elem(Elem::Boolean), expr),
            member(1, num_ty(), number),
        ])],
        Vec::new(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&plan, &request);

    Reservations::check_prefixes(|host| {
        let mut heap = Heap::new();
        let root = make_instance(&mut heap, 0, 0, Vec::new());
        let frame = make_frame(&mut heap, root, Some(0));
        let p = Place { frame, expr };
        let witnesses = try_witnesses(
            ctx,
            &mut heap,
            p,
            &Rep::Top(Parts::empty()),
            Mode::Cond,
            host,
        )?;
        let [Outcome::Violation(missing), Outcome::Val(yes), Outcome::Val(no)] = &witnesses[..]
        else {
            panic!("BUG: a condition has missing, true and false witnesses");
        };
        assert!(matches!(present(ctx, &mut heap, frame), Outcome::Violation(id) if id == *missing));
        assert_eq!(*yes, value_bool(&mut heap, true));
        assert_eq!(*no, value_bool(&mut heap, false));

        let frame = make_frame(&mut heap, root, Some(1));
        let p = Place {
            frame,
            expr: number,
        };
        let mut parts = Parts::empty();
        for n in 1..=35 {
            parts
                .other
                .insert(value_num(&mut heap, rationals::from_i64(n)));
        }
        let plain = Rep::Plain(true, parts);
        let all = try_witnesses(ctx, &mut heap, p, &plain, Mode::Pass, host)?;
        let values = try_witnesses(ctx, &mut heap, p, &plain, Mode::Values, host)?;
        assert_eq!(all.len(), 36);
        assert_eq!(values.len(), 35);
        let veto = raise(ctx, &mut heap, frame, Requirement::ListNotEmpty);
        assert!(matches!((all[0], veto), (Outcome::Violation(a), Outcome::Violation(b)) if a == b));
        for (i, outcome) in values.iter().enumerate() {
            let expected = value_num(&mut heap, rationals::from_i64(i as i64 + 1));
            assert!(matches!(outcome, Outcome::Val(id) if *id == expected));
            assert!(matches!(all[i+1], Outcome::Val(id) if id == expected));
        }
        Ok(())
    });
}

#[test]
fn joining_search_results_preserves_read_order_across_refusals() {
    use crate::eval::heap::Draft;
    use crate::eval::storage::Reservations;

    let mut heap = Heap::new();
    let unit = value_num(&mut heap, rationals::from_i64(1));
    let mut interval = unit;
    for _ in 0..64 {
        interval = heap.intern(Draft::Range(unit, interval));
    }
    let list = value_list(&mut heap, Vec::new());
    let first = Place { frame: 2, expr: 4 };
    let second = Place { frame: 3, expr: 4 };
    let third = Place { frame: 3, expr: 5 };
    let other = AResult {
        rep: Rep::of_outcome(&heap, Outcome::Val(list)),
        reads: vec![second, first, third],
    };
    let gathered = Reservations::check_prefixes(|host| {
        let mut g = super::Gathered::try_new(host)?;
        g.try_add(&heap, &[first, second, first], Outcome::Val(interval), host)?;
        assert!(matches!(g.rep, Rep::Single(v) if v == interval));
        g.try_join(&other, host)?;
        g.try_join_rep(&other.rep, host)?;
        Ok(g)
    });
    assert!(gathered.any);
    assert!(matches!(gathered.rep, Rep::Top(ref p) if p.lists.is_empty()));
    assert_eq!(
        gathered
            .reads
            .iter()
            .map(|p| (p.frame, p.expr))
            .collect::<Vec<_>>(),
        [(2, 4), (3, 4), (3, 5)]
    );
}

#[test]
fn search_preserves_fixed_entries_and_appends_only_the_remaining_needs() {
    use crate::eval::storage::Reservations;

    let fixed = (0..65)
        .map(|expr| Entry {
            place: Place { frame: 9, expr },
            outcome: Outcome::Val(expr + 200),
        })
        .collect::<Vec<_>>();
    let missing = (0..33)
        .map(|expr| Place { frame: 2, expr })
        .collect::<Vec<_>>();
    let (memo, more) = Reservations::check_prefixes(|host| {
        let memo = super::search_memo(&fixed, host)?;
        let mut more = vec![fixed[0].place];
        super::remaining_needs(&missing, &mut more, host)?;
        Ok((memo, more))
    });
    assert_eq!(memo.entries.len(), fixed.len());
    for (i, entry) in fixed.iter().enumerate() {
        assert_eq!(memo.index_of(entry.place), Some(i));
        assert!(matches!(memo.entries[i].outcome, Outcome::Val(v) if v == i + 200));
    }
    assert_eq!(more.len(), missing.len());
    assert_eq!((more[0].frame, more[0].expr), (9, 0));
    for (i, p) in more.iter().enumerate().skip(1) {
        assert_eq!((p.frame, p.expr), (2, i));
    }
}

#[test]
fn projection_keeps_the_first_miss_and_appends_every_later_miss_in_order() {
    use super::Parts;
    use crate::eval::storage::Reservations;

    let at = |expr| Place { frame: 3, expr };
    let mut reps = ReadReps::new();
    reps.give(at(0), Rep::Top(Parts::empty()));
    let places = (0..48).map(|i| at(i % 7)).collect::<Vec<_>>();
    let more = Reservations::check_prefixes(|host| {
        let mut more = vec![at(9)];
        match super::try_need_all(&reps, &places, &mut more, host) {
            Err(Halt::Stop(reason)) => Err(reason),
            Err(Halt::Need(first)) => {
                assert_eq!((first.frame, first.expr), (3, 1));
                Ok(more)
            }
            Ok(()) => panic!("BUG: only the first member has a set"),
        }
    });
    let expected = std::iter::once((3, 9))
        .chain((2..48).map(|i| i % 7).filter(|i| *i != 0).map(|i| (3, i)))
        .collect::<Vec<_>>();
    assert_eq!(
        more.iter().map(|p| (p.frame, p.expr)).collect::<Vec<_>>(),
        expected
    );
}

#[test]
fn checked_search_replays_each_reservation_across_alternatives() {
    use super::{try_search, Look, Mode, Parts};
    use crate::eval::storage::Reservations;

    let mut exprs = Exprs::new();
    let condition = exprs.intern(Node::Name(0));
    let yes = exprs.intern(Node::Name(1));
    let no = exprs.intern(Node::Name(2));
    let choice = exprs.intern(Node::Choose(
        no,
        vec![Branch {
            condition,
            value: yes,
        }],
        Ty::Elem(Elem::Boolean),
    ));
    let plan = prepared(
        exprs,
        vec![plain(vec![member(3, Ty::Elem(Elem::Boolean), choice)])],
        Vec::new(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&plan, &request);

    for complete in [false, true] {
        Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let root = make_instance(&mut heap, 0, 0, Vec::new());
            let frame = make_frame(&mut heap, root, Some(3));
            let at = |expr| Place { frame, expr };
            let mut reps = ReadReps::new();
            reps.give(at(condition), Rep::Top(Parts::empty()));
            if complete {
                reps.give(at(yes), Rep::Single(value_bool(&mut heap, true)));
                reps.give(at(no), Rep::Single(value_bool(&mut heap, false)));
            }
            let mut more = vec![at(choice)];
            match try_search(
                &mut heap,
                Look { ctx, reps: &reps },
                at(choice),
                Mode::Cond,
                &[],
                &mut more,
                host,
            ) {
                Err(Halt::Stop(reason)) => return Err(reason),
                Err(Halt::Need(first)) => {
                    assert!(!complete);
                    assert_eq!((first.frame, first.expr), (frame, yes));
                    assert_eq!(
                        more.iter().map(|p| (p.frame, p.expr)).collect::<Vec<_>>(),
                        [(frame, choice), (frame, no)]
                    );
                }
                Ok(gathered) => {
                    assert!(complete);
                    assert!(gathered.any);
                    assert_eq!(
                        gathered
                            .reads
                            .iter()
                            .map(|p| (p.frame, p.expr))
                            .collect::<Vec<_>>(),
                        [(frame, condition), (frame, yes), (frame, no)]
                    );
                    assert_eq!(more.len(), 1);
                    assert_eq!(more[0].expr, choice);
                    assert!(matches!(gathered.rep, Rep::Top(_)));
                }
            }
            Ok(())
        });
    }
}

#[test]
fn ordered_demand_keeps_repeated_misses_before_the_empty_operand_only() {
    use crate::eval::storage::Reservations;

    let at = |expr| Place { frame: 2, expr };
    let mut reps = ReadReps::new();
    reps.give(at(0), Rep::Top(super::Parts::empty()));
    reps.give(at(1), Rep::empty());
    let mut places = (0..64).map(|i| at(2 + i % 3)).collect::<Vec<_>>();
    places.extend([at(0), at(1), at(6)]);
    let tail = Reservations::check_prefixes(|host| {
        let mut more = vec![at(9)];
        match super::try_need_in_order(&reps, &places, &mut more, host) {
            Err(Halt::Stop(reason)) => Err(reason),
            Err(Halt::Need(first)) => {
                assert_eq!((first.frame, first.expr), (2, 2));
                Ok(more)
            }
            Ok(_) => panic!("BUG: the first operand is missing"),
        }
    });
    let expected = std::iter::once((2, 9)).chain((1..64).map(|i| (2, 2 + i % 3)));
    assert_eq!(
        tail.iter().map(|p| (p.frame, p.expr)).collect::<Vec<_>>(),
        expected.collect::<Vec<_>>()
    );
    assert!(matches!(
        super::try_need_in_order(&reps, &places[64..], &mut Vec::new(), &mut super::Direct),
        Ok(false)
    ));
    assert!(matches!(
        super::try_need_in_order(&reps, &places[64..65], &mut Vec::new(), &mut super::Direct),
        Ok(true)
    ));
}

#[test]
fn distinct_operands_keep_both_frame_and_expression_across_index_growth() {
    use crate::eval::storage::Reservations;

    let places = (0..128)
        .flat_map(|i| {
            let p = Place {
                frame: i / 4,
                expr: i % 4,
            };
            [p, p, Place { frame: 0, expr: 0 }]
        })
        .collect::<Vec<_>>();
    let reads = Reservations::check_prefixes(|host| super::try_distinct(&places, host));
    assert_eq!(
        reads.iter().map(|p| (p.frame, p.expr)).collect::<Vec<_>>(),
        (0..128).map(|i| (i / 4, i % 4)).collect::<Vec<_>>()
    );
}

#[test]
fn junctions_stop_at_the_first_decisive_operand_across_refusals() {
    use crate::eval::query::table::Parts;
    use crate::eval::storage::Reservations;

    let mut exprs = Exprs::new();
    let x = exprs.intern(Node::Name(0));
    let y = exprs.intern(Node::Name(1));
    let z = exprs.intern(Node::Name(2));
    let program = prepared(exprs, vec![plain(vec![member(0, num_ty(), x)])], Vec::new());
    let request = Request::new();
    let ctx = Ctx::new(&program, &request);
    for absorbing in [true, false] {
        for decisive in [true, false] {
            Reservations::check_prefixes(|host| {
                let mut heap = Heap::new();
                let root = make_instance(&mut heap, 0, 0, Vec::new());
                let frame = make_frame(&mut heap, root, Some(0));
                let at = |expr| Place { frame, expr };
                let mut reps = ReadReps::new();
                reps.give(at(x), Rep::Top(Parts::empty()));
                let end = if decisive { absorbing } else { !absorbing };
                let value = boolean(&mut heap, end);
                reps.give(at(y), Rep::of_outcome(&heap, value));
                let look = super::Look { ctx, reps: &reps };
                let mut g = super::Gathered::try_new(host)?;
                let operands = [at(x), at(y), at(z)];
                let ps = if decisive {
                    &operands[..]
                } else {
                    &operands[..2]
                };
                match super::lists::try_junction(
                    &mut heap,
                    look,
                    Some(at(z)),
                    ps,
                    absorbing,
                    &mut g,
                    host,
                ) {
                    Err(Halt::Stop(reason)) => return Err(reason),
                    Err(Halt::Need(_)) => panic!("BUG: a decisive operand ends the scan"),
                    Ok(()) => {}
                }
                assert_eq!(
                    g.reads.iter().map(|p| p.expr).collect::<Vec<_>>(),
                    [z, x, y]
                );
                if decisive {
                    assert!(Rep::same(&g.rep, &Rep::of_outcome(&heap, value)));
                } else {
                    assert!(Rep::same(&g.rep, &Rep::Top(Parts::empty())));
                }
                Ok(())
            });
        }
    }
}

#[test]
fn boolean_dispatch_shares_duplicate_operands_and_stops_before_missing_suffixes() {
    use crate::eval::storage::Reservations;

    let mut exprs = Exprs::new();
    let x = exprs.intern(Node::Name(0));
    let y = exprs.intern(Node::Name(1));
    let z = exprs.intern(Node::Name(2));
    let program = prepared(exprs, vec![plain(vec![member(0, num_ty(), x)])], Vec::new());
    let request = Request::new();
    let ctx = Ctx::new(&program, &request);
    for absorbing in [true, false] {
        for decisive in [true, false] {
            Reservations::check_prefixes(|host| {
                let mut heap = Heap::new();
                let root = make_instance(&mut heap, 0, 0, Vec::new());
                let frame = make_frame(&mut heap, root, Some(0));
                let at = |expr| Place { frame, expr };
                let mut reps = ReadReps::new();
                let pass = boolean(&mut heap, !absorbing);
                let end = if decisive {
                    boolean(&mut heap, absorbing)
                } else {
                    pass
                };
                reps.give(at(x), Rep::of_outcome(&heap, pass));
                reps.give(at(y), Rep::of_outcome(&heap, end));
                let look = super::Look { ctx, reps: &reps };
                match super::try_and_or(&mut heap, look, frame, &[x, x, y, x, z], absorbing, host) {
                    Err(Halt::Stop(reason)) => return Err(reason),
                    Err(Halt::Need(p)) => {
                        assert!(!decisive);
                        assert_eq!((p.frame, p.expr), (frame, z));
                    }
                    Ok(result) => {
                        assert!(decisive);
                        assert_eq!(
                            result.reads.iter().map(|p| p.expr).collect::<Vec<_>>(),
                            [x, y]
                        );
                        assert!(Rep::same(&result.rep, &Rep::of_outcome(&heap, end)));
                    }
                }
                Ok(())
            });
        }
    }
}

#[test]
fn element_frames_keep_the_position_of_each_occurrence_across_refusals() {
    use crate::eval::storage::Reservations;

    let lo = list_ops();
    for count in [0, 1, 25] {
        Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let root = make_instance(&mut heap, 0, 0, Vec::new());
            let frame = make_frame(&mut heap, root, Some(0));
            let place = Place {
                frame,
                expr: lo.ops[3],
            };
            let t = thunk_pending(&mut heap, lo.x[0], frame);
            let list = value_list(&mut heap, vec![t; count]);
            let (ts, ps) = super::lists::try_element_places(&mut heap, place, list, lo.b, host)?;
            assert_eq!(ts, vec![t; count]);
            assert_eq!(ps.len(), count);
            for (i, p) in ps.iter().enumerate() {
                let bound = frame_extend(&mut heap, frame, place.expr, t, i + 1);
                assert_eq!((p.frame, p.expr), (bound, lo.b));
            }
            Ok(())
        });
    }
}

#[test]
fn first_and_last_keep_their_selected_row_and_search_prefix_across_refusals() {
    use crate::eval::storage::Reservations;

    let lo = list_ops();
    let request = Request::new();
    let ctx = Ctx::new(&lo.p, &request);
    for first in [true, false] {
        for pending in [true, false] {
            Reservations::check_prefixes(|host| {
                let mut heap = Heap::new();
                let root = make_instance(&mut heap, 0, 0, Vec::new());
                let frame = make_frame(&mut heap, root, Some(0));
                let at = |expr| Place { frame, expr };
                let op = if first { lo.ops[9] } else { lo.ops[10] };
                let mut reps = ReadReps::new();
                let mut rows = Vec::new();
                let mut values = Vec::new();
                for (i, expr) in lo.x.iter().copied().enumerate() {
                    let o = num(&mut heap, 5 + i as i64);
                    values.push(o);
                    rows.push(if pending {
                        reps.give(at(expr), Rep::of_outcome(&heap, o));
                        thunk_pending(&mut heap, expr, frame)
                    } else {
                        thunk_ready(&mut heap, value_of(o))
                    });
                }
                let list = value_list(&mut heap, rows);
                reps.give(at(lo.l), Rep::of_outcome(&heap, Outcome::Val(list)));
                let mut more = vec![at(op)];
                let answer = match super::lists::try_end(
                    ctx,
                    &mut heap,
                    super::Look { ctx, reps: &reps },
                    at(op),
                    lo.l,
                    &mut more,
                    host,
                ) {
                    Ok(answer) => answer,
                    Err(Halt::Stop(reason)) => return Err(reason),
                    Err(Halt::Need(_)) => panic!("BUG: all rows are available"),
                };
                let index = if first { 0 } else { lo.x.len() - 1 };
                let expected = Rep::of_outcome(&heap, values[index]);
                assert!(Rep::same(&answer.rep, &expected));
                let mut reads = vec![lo.l];
                if pending {
                    reads.push(lo.x[index]);
                }
                assert_eq!(
                    answer.reads.iter().map(|p| p.expr).collect::<Vec<_>>(),
                    reads
                );
                assert_eq!(more.iter().map(|p| p.expr).collect::<Vec<_>>(), [op]);
                Ok(())
            });
        }
    }
}

#[test]
fn find_pays_for_reachable_predicates_candidates_and_the_no_match_result() {
    use crate::eval::storage::Reservations;

    let lo = list_ops();
    let request = Request::new();
    let ctx = Ctx::new(&lo.p, &request);
    for selected in [Some(1), None] {
        for supplied in [false, true] {
            Reservations::check_prefixes(|host| {
                let mut heap = Heap::new();
                let root = make_instance(&mut heap, 0, 0, Vec::new());
                let frame = make_frame(&mut heap, root, Some(0));
                let at = |expr| Place { frame, expr };
                let op = lo.ops[3];
                let rows =
                    lo.x.iter()
                        .map(|&expr| thunk_pending(&mut heap, expr, frame))
                        .collect();
                let list = value_list(&mut heap, rows);
                let predicates = body_places(&mut heap, frame, op, list, lo.b);
                let mut reps = ReadReps::new();
                let mut reads = vec![at(lo.l)];
                for (i, &p) in predicates.iter().enumerate() {
                    let matched = selected == Some(i);
                    let value = boolean(&mut heap, matched);
                    reps.give(p, Rep::of_outcome(&heap, value));
                    reads.push(p);
                    if matched {
                        break;
                    }
                }
                let expected = if let Some(i) = selected {
                    let value = num(&mut heap, 12);
                    let rep = Rep::of_outcome(&heap, value);
                    if supplied {
                        reps.give(at(lo.x[i]), rep.copy());
                        reads.push(at(lo.x[i]));
                    }
                    rep
                } else {
                    let value = fin(ctx, &mut heap, frame);
                    Rep::of_outcome(&heap, value)
                };
                let input = super::lists::At {
                    ctx,
                    look: super::Look { ctx, reps: &reps },
                    place: at(op),
                    rho: at(lo.l),
                };
                let mut gathered = super::Gathered::try_new(host)?;
                match super::lists::try_find(&mut heap, input, list, lo.b, &mut gathered, host) {
                    Err(Halt::Stop(reason)) => return Err(reason),
                    Err(Halt::Need(p)) => {
                        assert_eq!(selected, Some(1));
                        assert!(!supplied);
                        assert_eq!((p.frame, p.expr), (frame, lo.x[1]));
                        assert!(gathered.reads.is_empty());
                    }
                    Ok(()) => {
                        assert!(selected.is_none() || supplied);
                        assert!(Rep::same(&gathered.rep, &expected));
                        let ordered =
                            |ps: &[Place]| ps.iter().map(|p| (p.frame, p.expr)).collect::<Vec<_>>();
                        assert_eq!(ordered(&gathered.reads), ordered(&reads));
                    }
                }
                Ok(())
            });
        }
    }
}

#[test]
fn list_body_violations_keep_their_kind_and_pay_for_each_intermediate_index() {
    use crate::eval::storage::Reservations;

    let lo = list_ops();
    let request = Request::new();
    let ctx = Ctx::new(&lo.p, &request);
    for op in [1, 2, 3, 6, 7] {
        for missing in [false, true] {
            Reservations::check_prefixes(|host| {
                let mut heap = Heap::new();
                let root = make_instance(&mut heap, 0, 0, Vec::new());
                let frame = make_frame(&mut heap, root, Some(0));
                let at = |expr| Place { frame, expr };
                let value = num(&mut heap, 12);
                let row = thunk_ready(&mut heap, value_of(value));
                let list = value_list(&mut heap, vec![row]);
                let place = at(lo.ops[op]);
                let predicate = body_places(&mut heap, frame, place.expr, list, lo.b)[0];
                let cause = if missing {
                    present(ctx, &mut heap, frame)
                } else {
                    fin(ctx, &mut heap, frame)
                };
                let mut reps = ReadReps::new();
                reps.give(predicate, Rep::of_outcome(&heap, cause));
                let input = super::lists::At {
                    ctx,
                    look: super::Look { ctx, reps: &reps },
                    place,
                    rho: at(lo.l),
                };
                let mut gathered = super::Gathered::try_new(host)?;
                let start = host.sizes.len();
                let result = if op == 3 {
                    super::lists::try_find(&mut heap, input, list, lo.b, &mut gathered, host)
                } else {
                    super::lists::try_elementwise(
                        &mut heap,
                        input,
                        list,
                        lo.b,
                        &mut gathered,
                        &mut Vec::new(),
                        host,
                    )
                };
                match result {
                    Err(Halt::Stop(reason)) => return Err(reason),
                    Err(Halt::Need(_)) => panic!("BUG: the only predicate was supplied"),
                    Ok(()) => {}
                }
                assert_eq!(gathered.rep.is_top(), missing);
                assert!(gathered.any);
                assert_eq!(gathered.reads.len(), 2);
                for (p, q) in gathered.reads.iter().zip([at(lo.l), predicate]) {
                    assert_eq!((p.frame, p.expr), (q.frame, q.expr));
                }
                // Each empty set of parts starts three indexes. All operators build
                // the violation and merge it. Find also copies the predicate, and
                // a missing predicate admits a separate no-match result and merge.
                let sets = match (op, missing) {
                    (3, true) => 5,
                    (3, false) => 3,
                    _ => 2,
                };
                assert_eq!(
                    host.sizes[start..].iter().filter(|&&n| n == 16).count(),
                    3 * sets
                );
                Ok(())
            });
        }
    }
}

#[test]
fn ready_rows_request_distinct_missing_keys_in_one_suspension() {
    use crate::eval::storage::Reservations;

    let ko = keyed_ops();
    let request = Request::new();
    let ctx = Ctx::new(&ko.p, &request);
    for expr in [ko.unique, ko.index] {
        Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let root = make_instance(&mut heap, 0, 0, Vec::new());
            let frame = make_frame(&mut heap, root, Some(0));
            let at = |expr| Place { frame, expr };
            let (i1, j1) = inst(&mut heap, 2, 1);
            let (i2, j2) = inst(&mut heap, 2, 2);
            let r1 = thunk_ready(&mut heap, value_of(j1));
            let r2 = thunk_ready(&mut heap, value_of(j2));
            let pending = thunk_pending(&mut heap, ko.x[0], frame);
            let rows = value_list(&mut heap, vec![r1, r2, r1, pending]);
            let mut world = World::new();
            world.set(at(ko.l), vec![Outcome::Val(rows)]);
            let supplied = key_place(ctx, &mut heap, i1, 0);
            world.set(supplied, vec![num(&mut heap, 42)]);
            let reps = world.reps(&heap);
            let mut more = vec![at(expr)];
            let first = match super::lists::try_keyed(
                &mut heap,
                super::Look { ctx, reps: &reps },
                at(expr),
                ko.l,
                &mut more,
                host,
            ) {
                Err(Halt::Stop(reason)) => return Err(reason),
                Err(Halt::Need(p)) => p,
                Ok(_) => panic!("BUG: three row keys are still missing"),
            };
            let position = |p: Place| (p.frame, p.expr);
            assert_eq!(position(first), position(key_place(ctx, &mut heap, i1, 1)));
            assert_eq!(
                more.into_iter().map(position).collect::<Vec<_>>(),
                [
                    at(expr),
                    key_place(ctx, &mut heap, i2, 0),
                    key_place(ctx, &mut heap, i2, 1),
                ]
                .map(position)
            );
            Ok(())
        });
    }
}

#[test]
fn keyed_rows_keep_candidate_order_and_share_one_reservation_history() {
    use crate::eval::storage::Reservations;

    let ko = keyed_ops();
    let request = Request::new();
    let ctx = Ctx::new(&ko.p, &request);
    for expr in [ko.unique, ko.index] {
        for alternatives in 0..=2 {
            Reservations::check_prefixes(|host| {
                let mut heap = Heap::new();
                let root = make_instance(&mut heap, 0, 0, Vec::new());
                let frame = make_frame(&mut heap, root, Some(0));
                let at = |expr| Place { frame, expr };
                let (i1, j1) = inst(&mut heap, 1, 1);
                let (i2, j2) = inst(&mut heap, 1, 2);
                let ready = thunk_ready(&mut heap, value_of(j1));
                let pending = thunk_pending(&mut heap, ko.x[0], frame);
                let rows = value_list(&mut heap, vec![ready, pending, ready]);
                let mut world = World::new();
                world.set(at(ko.l), vec![Outcome::Val(rows)]);
                let values = match alternatives {
                    0 => Vec::new(),
                    1 => vec![j2],
                    _ => vec![j2, j1, present(ctx, &mut heap, frame)],
                };
                world.set(at(ko.x[0]), values);
                let q1 = key_place(ctx, &mut heap, i1, 0);
                let q2 = key_place(ctx, &mut heap, i2, 0);
                world.set(q1, vec![num(&mut heap, 2)]);
                world.set(q2, vec![num(&mut heap, 3)]);
                let reps = world.reps(&heap);
                let mut more = vec![at(expr)];
                let answer = match super::lists::try_keyed(
                    &mut heap,
                    super::Look { ctx, reps: &reps },
                    at(expr),
                    ko.l,
                    &mut more,
                    host,
                ) {
                    Ok(answer) => answer,
                    Err(Halt::Stop(reason)) => return Err(reason),
                    Err(Halt::Need(_)) => panic!("BUG: every key and element has a set"),
                };
                assert_eq!(more.iter().map(|p| p.expr).collect::<Vec<_>>(), [expr]);
                let expected = brute_keys(ctx, &mut heap, &world, at(expr), at(ko.l));
                assert!(Rep::same(&answer.rep, &expected.rep));
                assert!(same_reads(&answer.reads, &expected.reads));
                if alternatives == 2 {
                    let order = |p: &Place| (p.frame, p.expr);
                    assert_eq!(
                        answer.reads.iter().map(order).collect::<Vec<_>>(),
                        [at(ko.l), q1, at(ko.x[0]), q2]
                            .iter()
                            .map(order)
                            .collect::<Vec<_>>()
                    );
                }
                Ok(())
            });
        }
    }
}

#[test]
fn body_dispatch_carries_the_list_violation_into_every_row_operation() {
    use crate::eval::storage::Reservations;

    let lo = list_ops();
    let request = Request::new();
    let ctx = Ctx::new(&lo.p, &request);
    for op in 0..8 {
        for whole_step in [false, true] {
            Reservations::check_prefixes(|host| {
                let mut heap = Heap::new();
                let root = make_instance(&mut heap, 0, 0, Vec::new());
                let frame = make_frame(&mut heap, root, Some(0));
                let at = |expr| Place { frame, expr };
                let amount = num(&mut heap, 12);
                let row = thunk_ready(&mut heap, value_of(amount));
                let list = value_list(&mut heap, vec![row]);
                let place = at(lo.ops[op]);
                let mut world = World::new();
                world.set(
                    at(lo.l),
                    vec![Outcome::Val(list), fin(ctx, &mut heap, frame)],
                );
                if op != 0 {
                    let body = body_places(&mut heap, frame, place.expr, list, lo.b)[0];
                    let result = if matches!(op, 1 | 3..=5) {
                        Outcome::Val(value_bool(&mut heap, true))
                    } else {
                        amount
                    };
                    world.set(body, vec![result]);
                }
                let reps = world.reps(&heap);
                let mut more = vec![place];
                let result = if whole_step {
                    super::try_abstract_step(ctx, &mut heap, &reps, place, &mut more, host)
                } else {
                    super::lists::try_body_operator(
                        ctx,
                        &mut heap,
                        super::Look { ctx, reps: &reps },
                        place,
                        lo.l,
                        &mut more,
                        host,
                    )
                };
                let answer = match result {
                    Ok(answer) => answer,
                    Err(Halt::Stop(reason)) => return Err(reason),
                    Err(Halt::Need(_)) => panic!("BUG: list and body were supplied"),
                };
                let expected = brute(ctx, &mut heap, &world, place);
                assert!(Rep::same(&answer.rep, &expected.rep));
                assert!(same_reads(&answer.reads, &expected.reads));
                assert_eq!(
                    more.iter().map(|p| p.expr).collect::<Vec<_>>(),
                    [place.expr]
                );
                Ok(())
            });
        }
    }
}
