//! Tests of the room: the counts of small programs as `Room.lean` gives them, worked out by hand
//! term by term in the comments.

use crate::ir::annotations::{AnnNode, Annotations, MemberAnn};
use crate::ir::program::{Definition, Exprs, Member, Node, Program};
use crate::ir::syntax::{Elem, Ty};
use crate::math::rationals::from_i64;
use crate::plan::room::{member_counts, query_room, Cnt, ROOM_CAP};
use crate::plan::tests::{base, limits, mapping};
use crate::plan::Shared;

fn same(c: Cnt, v: u128, ei: u128, el: u128, fa: u128, ee: u128) -> bool {
    c.v == v && c.ei == ei && c.el == el && c.fa == fa && c.ee == ee
}

/// `Room.H0` at the bound `b`.
fn h0(b: u128) -> u128 {
    (1 << 41) + (1 << 32) + 1 + ((1 << 30) + (1 << 26) + 31) * b + 2 * b * b
}

/// `x = given` (label 0) and `y = x + 1` (label 1), one frame, `N = 10`.
///
/// Counts: `x` is `given` of a number with no argument: `supplied` is `Cnt.one`, so
/// `⟨1, 0, 0, 1, 0⟩`; `y` and the number are `Cnt.one`; the name `x` reads `x`.
///
/// `Occ.cells`, with `s0 = 16 + 0 + 3 * 4 = 28`, `F = 1`, no abstract place:
/// - the `given`: `Λ = 1 + 1`, `rd = rc = 1`, `R = 0 + 1`: `2 * (28 + 4 + 4) + 15 * 1 + 16 = 103`;
/// - `x + 1`: `Λ = 1`, `rd = rc = 2` (the parts): `1 * (28 + 8 + 4) + 15 * 2 + 16 = 86`;
/// - the name `x`: `Λ = 1 + 1`, `rd = 1`: `103`;
/// - the number: `Λ = 1`, `rd = 0`: `1 * (28 + 0 + 4) + 0 + 16 = 48`.
///
/// So `Hq0 = 3 * 340`, `Hsup = 2^40` (a `given`), `Hglob = 3 * 1 * (3 + 2)`, no unit, no row:
/// `Hq = 1020 + 2^40 + 15`. The bound is the 4 occurrences, so `V = H0 4 + Hq` and the room is
/// `V * 96`, above every other entry (`tableBytes V = 32 V + 256`).
#[test]
fn the_room_of_a_given_and_a_sum_by_hand() {
    let (program, annotations) = base();
    let shared = Shared::new(&program, &annotations, &limits());
    let members = member_counts(&program, &annotations, &shared.occs, 10);
    assert!(same(members[0][0].1, 1, 0, 0, 1, 0));
    assert!(same(members[0][1].1, 1, 0, 0, 0, 0));
    let room = query_room(&program, &annotations, &shared.occs, &shared.frames, 10);
    let v = h0(4) + 1020 + (1 << 40) + 15;
    assert_eq!(room, v * 96);
    assert!(room <= ROOM_CAP);
}

/// The base program with `z = map [1] with the element` (label 2), one frame, `N = 10`.
///
/// Counts: the list `[1]` (length 1) is `⟨1, 1, 1, 1, 1⟩`; the element, with the list pushed, is
/// `⟨1 + 1, 0, 0, 0, 0⟩` (abstract `ei`, concrete `ee`); the map is
/// `⟨1, len al * 2, len al, 1, 2⟩ = ⟨1, 4, 2, 1, 2⟩`.
///
/// The occurrences of `z`, besides the 340 cells of `x` and `y`:
/// - the map, `F = 1`: `Λ = 1`, `rd = rc = 1`, `R = 1 + 1`: `(28 + 4 + 8) + 15 + 16 = 71`;
///   `rrOne = rr = 1 + 2`;
/// - the list, `F = 1`: `Λ = 1`, `rd = 0`, `R = 2`: `(28 + 0 + 8) + 0 + 16 = 52`;
/// - the number in it, a producer: `48`, `rrOne = 0`, no families;
/// - the element, a producer, `F = al.total + 1 = 2`, abstract frames `[⟨1, min 1 3⟩]` (`sa = 1`),
///   one operand (`s0 = 16 + 3 * 5 = 31`), `Λ = 1 + 2`, `rd = rc = 1`, `R = 0 + 2`:
///   `3 * (2 * 31 + 4 * 2 + 4 * 2) + 3 * 1 * (31 + 4 + 4) + 3 * 6 * (2 + 1) + 17 * 2 = 439`;
///   `rrOne = 1 + 1` (the element thunks of the operand), `rr = 2 + 1 + 1` (`absT 0`).
///
/// So the cells are `340 + 71 + 52 + 48 + 439 = 950`, `rrfaE = 2` (the element), and the element
/// materializes `absT 0 * (1 + 2) = 3`. `Hq = 3 * 950 + 2^40 + 3 * 1 * (3 + 3)`, the bound is 9.
#[test]
fn the_room_of_a_map_by_hand() {
    let (program, annotations) = mapping(1);
    let shared = Shared::new(&program, &annotations, &limits());
    let members = member_counts(&program, &annotations, &shared.occs, 10);
    assert!(same(members[0][2].1, 1, 4, 2, 1, 2));
    let room = query_room(&program, &annotations, &shared.occs, &shared.frames, 10);
    let v = h0(9) + 3 * 950 + (1 << 40) + 18;
    assert_eq!(room, v * 96);
}

fn ann(rank: usize, length: usize, total: usize, parts: &[usize]) -> AnnNode {
    AnnNode {
        rank,
        layer: 0,
        length,
        total,
        parts: parts.to_vec(),
    }
}

/// Two definitions: the root 0 with `r = given` (label 0), a list of rows of 1 with the evidence
/// length and total 10; and 1 with `z = map [1] with the element` (label 0), as in `mapping`.
/// Expressions: 0 `given`, 1 `1`, 2 `[1]`, 3 the element, 4 the `map`; the annotations the same.
fn rows_of_a_map() -> (Program, Annotations) {
    let mut exprs = Exprs::new();
    let given = exprs.intern(Node::Given(0, None));
    let one = exprs.intern(Node::Number(from_i64(1)));
    let list = exprs.intern(Node::List(vec![one], Elem::Number));
    let element = exprs.intern(Node::Binder(0));
    let map = exprs.intern(Node::Map(list, element));
    let definitions = vec![
        Definition {
            members: vec![Member {
                label: 0,
                ty: Ty::List(Elem::Row(1)),
                about: 0,
                expr: given,
            }],
            key: Vec::new(),
            tables: Vec::new(),
        },
        Definition {
            members: vec![Member {
                label: 0,
                ty: Ty::List(Elem::Number),
                about: 0,
                expr: map,
            }],
            key: Vec::new(),
            tables: Vec::new(),
        },
    ];
    let program = Program {
        exprs,
        definitions,
        measures: Vec::new(),
        root: 0,
    };
    let nodes = vec![
        ann(0, 10, 10, &[]),
        ann(0, 0, 0, &[]),
        ann(1, 1, 1, &[1]),
        ann(1, 0, 0, &[]),
        ann(2, 1, 1, &[2, 3]),
    ];
    let members = vec![
        MemberAnn {
            definition: 0,
            label: 0,
            root: 0,
        },
        MemberAnn {
            definition: 1,
            label: 0,
            root: 4,
        },
    ];
    let annotations = Annotations {
        nodes,
        members,
        sizes: Vec::new(),
        unit_ranks: Vec::new(),
    };
    (program, annotations)
}

/// `rows_of_a_map`, `N = 10`: the region of a root of 1 is walked with the frames of a region
/// (`Room.regC`: `occW P A N true`).
///
/// Frames: 0 is the root (1), 1 has the rows a request supplies (`2 * N = 20`). Counts: `r` is
/// `supplied`, `⟨1, 11, 11, 1, 1⟩`, with the `given`: `⟨1, 11, 11, 2, 1⟩`; `z` is `⟨1, 4, 2, 1, 2⟩`.
///
/// `Occ.cells` of the program (`reg = false`, `s0 = 28`, with an operand `31`):
/// - the `given`, `F = 1`: `Λ = 2`, `rd = rc = 1`, `R = 10 + 1`: `2 * (28 + 4 + 44) + 15 + 16 = 183`;
///   `rrOne = rr = 1`;
/// - the `map`, `F = 20`: `Λ = 1`, `rc = 1`, `R = 1 + 20`: `(560 + 80 + 84) + 15 * 20 + 16 * 20 =
///   1344`; `rrOne = 3`, `rr = 20 + 2 * 20 = 60`;
/// - the list, `F = 20`, `R = 21`: `(560 + 84) + 320 = 964`;
/// - the number in it, a producer, `F = 20`, `R = 20`: `(560 + 80) + 320 = 960`;
/// - the element, a producer, `F = 1 + 20`, abstract frames `[⟨20, min 20 41⟩]` (`sa = 20`),
///   `Λ = 3`, `rd = rc = 1`, `R = 21`: `3 * (21 * 31 + 84 + 84) + 3 * 20 * 39 + 18 * (21 + 20) +
///   17 * 21 = 5892`; `rrOne = 1 + 1`, `rr = 21 + 20 + 20`, it materializes `20 * (1 + 2) = 60`.
///
/// So `Hq0 = 3 * 9343`, the bound is `1 + 81 = 82`. The rows on a key of 1 are `rho = 1`, so
/// `Kd = 2 + 2 * 2 = 6`; `rootsMet 1 = 3 * 1 * 1`; `Hpath = 3 * (3 * 6 + 4) = 66`;
/// `Hglob = 3 * 1 * 4 + 3 * 20 * 4 + 3 * 6 = 270`.
///
/// The region of a root of 1 (`regionFrames = [0, 1]`, `reg = true`): the `map` `F = 1`, `R = 1 * 2`:
/// `40 + 15 + 16 = 71`; the list `52`; the number `48`; the element `F = 1 * (2 + 1) = 3`, abstract
/// frames `[⟨1, 1 * 1⟩]`: `3 * (93 + 12 + 12) + 3 * 1 * 39 + 18 * (3 + 1) + 17 * 3 = 591`. So
/// `regC = 762 + regB`, `regB = 1 + 1 + 1 + 3 = 6`, and `Hren = 3 * 3 * 768 = 6912`. The walk with
/// the frames of the program instead gives the element `F = 2` and `439` (as in
/// `the_room_of_a_map_by_hand`), `Hren = 9 * 615`.
///
/// `Hq = 28029 + 2^40 + 66 + 6912 + 270`, no unit; the room is `V * 96`, `V = H0 82 + Hq`.
#[test]
fn the_room_of_a_region_by_hand() {
    let (program, annotations) = rows_of_a_map();
    let shared = Shared::new(&program, &annotations, &limits());
    let members = member_counts(&program, &annotations, &shared.occs, 10);
    assert!(same(members[0][0].1, 1, 11, 11, 2, 1));
    assert!(same(members[1][0].1, 1, 4, 2, 1, 2));
    let room = query_room(&program, &annotations, &shared.occs, &shared.frames, 10);
    let v = h0(82) + 28029 + (1 << 40) + 66 + 6912 + 270;
    assert_eq!(room, v * 96);
}
