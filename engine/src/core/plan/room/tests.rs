//! Tests of the room: the counts of small programs as `Room.lean` gives them, worked out by hand
//! term by term in the comments.

use crate::ir::annotations::{AnnNode, Annotations, MemberAnn};
use crate::ir::program::{Definition, Exprs, Member, Node, Program};
use crate::ir::syntax::{Elem, Ty};
use crate::math::rationals::from_i64;
use crate::plan::reports::Limits;
use crate::plan::room::{lookup, member_counts, query_room, test_supplied_reads, Cnt, ROOM_CAP};
use crate::plan::tests::{base, limits, mapping};
use crate::plan::Shared;

fn same(c: Cnt, v: u128, ei: u128, el: u128, fa: u128, ee: u128, fe: u128) -> bool {
    c.v == v && c.ei == ei && c.el == el && c.fa == fa && c.ee == ee && c.fe == fe
}

/// `Room.H0` at the bound `b`.
fn h0(b: u128) -> u128 {
    (1 << 41) + (1 << 32) + 1 + ((1 << 30) + (1 << 26) + 31) * b + 2 * b * b
}

/// `x = given` (label 0) and `y = x + 1` (label 1), one frame, `N = 10`.
///
/// Counts: `x` is `given` of a number with no argument: `supplied` is `Cnt.one`, so
/// `⟨1, 0, 0, 1, 0, 0⟩`; `y` and the number are `⟨1, 0, 0, 1, 0, 0⟩` (one value, its own place
/// among its families); the name `x` reads `x`.
///
/// `Occ.cells`, with `s0 = 16 + 0 + 3 * 4 = 28`, `F = 1`, no abstract place, and the runs of the
/// step at a place, `Occ.runs = 1 + rrOne` (no rule reads outside the step here, so `1 + rd`):
/// - the `given`: `Λ = 1 + 1`, `rd = rc = 1`, `R = 0 + 1`: `2 * (28 + 4 + 4) + 15 * 1 + 16 = 103`;
///   runs `2`;
/// - `x + 1`: `Λ = 1`, `rd = rc = 2` (the parts): `1 * (28 + 8 + 4) + 15 * 2 + 16 = 86`; runs `3`;
/// - the name `x`: `Λ = 1 + 1`, `rd = 1`: `103`; runs `2`;
/// - the number: `Λ = 1`, `rd = 0`: `1 * (28 + 0 + 4) + 0 + 16 = 48`; runs `1`.
///
/// So `Hq0 = 3 * (2 * 103 + 3 * 86 + 2 * 103 + 48) = 3 * 718`, `Hsup = 2^40` (a `given`),
/// `Hglob = 3 * 1 * (3 + 2)`, no unit, no row: `Hq = 2154 + 2^40 + 15`. The bound is the 4 occurrences, so `V = H0 4 + Hq` and the room is
/// `V * 96`, above every other entry (`tableBytes V = 32 V + 256`).
#[test]
fn the_room_of_a_given_and_a_sum_by_hand() {
    let (program, annotations) = base();
    let shared = Shared::new(&program, &annotations, &limits());
    let sup = test_supplied_reads(
        &program,
        &annotations,
        &shared.occs,
        &shared.frames,
        limits().rows,
    );
    let members = member_counts(&program, &annotations, 10, &sup);
    assert!(same(lookup(&members, 0, 0), 1, 0, 0, 1, 0, 0));
    assert!(same(lookup(&members, 0, 1), 1, 0, 0, 1, 0, 0));
    let room = query_room(&program, &annotations, &shared.occs, &shared.frames, 10);
    let v = h0(4) + 2154 + (1 << 40) + 15;
    assert_eq!(room, v * 96);
    assert!(room <= ROOM_CAP);
}

#[test]
fn supplied_read_budget_preserves_labels_and_limits_each_site() {
    let reads = vec![vec![(5, 0), (8, 24)], vec![], vec![(3, 5), (9, 6)]];
    assert_eq!(super::request_reads(reads.clone(), None), reads);
    assert_eq!(
        super::request_reads(reads.clone(), Some((1, 0))),
        vec![vec![(5, 0), (8, 0)], vec![], vec![(3, 0), (9, 0)]]
    );
    assert_eq!(
        super::request_reads(reads, Some((8, 55))),
        vec![vec![(5, 0), (8, 6)], vec![], vec![(3, 5), (9, 6)]]
    );
}

#[test]
fn request_room_includes_total_replay_and_query_storage() {
    let (program, annotations) = base();
    let shared = Shared::new(&program, &annotations, &limits());
    assert_eq!(
        super::run_bounds(&program, &annotations, &shared.occs),
        (2, 0)
    );
    // Four occurrences, push and step each cost 36 cells, plus two copies of the input.
    assert_eq!(
        super::total_and_explanation(&program, &annotations, &shared.occs, 4, 1, 16, 2154 + 15),
        4 + 75 * 4 + 16 + 36 * 4 + 16 + 2 * (2154 + 15)
    );
    let room = |initial, cost| {
        crate::plan::query_room_for(&program, &annotations, 10, initial, cost, false)
    };
    let heap = 480 + 2 * 4 * 4 + 3 * (2154 + 15) + 16;
    assert_eq!(
        room(1, 16),
        (heap * 96_u128).max(4 * super::ROOM_LIMBS as u128)
    );
    assert!(room(u64::MAX, 16) > ROOM_CAP);
    assert!(room(1, u64::MAX) > ROOM_CAP);
}

/// The base program with `z = map [1] with the element` (label 2), one frame, `N = 10`.
///
/// Counts: the number is `⟨1, 0, 0, 1, 0, 0⟩`; the list `[1]` (length 1) is `⟨1, 1, 1, 1, 1, 1⟩`
/// (`fe` the families of the number); the element, with the list pushed, is
/// `⟨1 + 1, 0, 0, 1 + 1, 0, 0⟩` (abstract `ei` and `el * fe`, concrete `ee` and `fe`); the map is
/// `⟨1, len al * 2, len al, 1, 2, 2⟩ = ⟨1, 4, 2, 1, 2, 2⟩` (`fe` the families of its body).
///
/// The occurrences of `z`, besides the 340 cells of `x` and `y`:
/// - the map, `F = 1`: `Λ = 1`, `rd = rc = 1`, `R = 1 + 1`: `(28 + 4 + 8) + 15 + 16 = 71`;
///   `rrOne = rr = 1 + 2`;
/// - the list, `F = 1`: `Λ = 1`, `rd = 0`, `R = 2`: `(28 + 0 + 8) + 0 + 16 = 52`;
/// - the number in it, a producer: `48`, `rrOne = 0`, one family (its place);
/// - the element, a producer, `F = al.total + 1 = 2`, abstract frames `[⟨1, min 1 3⟩]` (`sa = 1`),
///   one operand (`s0 = 16 + 3 * 5 = 31`), `Λ = 1 + 2`, `rd = rc = 1`, `R = 0 + 2`:
///   `3 * (2 * 31 + 4 * 2 + 4 * 2) + 3 * 1 * (31 + 4 + 4) + 3 * 6 * (2 + 1) + 17 * 2 = 439`;
///   `rrOne = 1 + 1` (the element thunks of the operand), `rr = 2 + 1 + 1` (`absT 0`).
///
/// So the cells are `340 + 71 + 52 + 48 + 439 = 950`, `rrfaE = 2 + 2` (the element: `rrOne` and
/// its families), and the element materializes `absT 0 * (1 + 4) = 5`. With the runs `1 + rrOne` of each (`718` for `x` and `y`,
/// the map `4`, the list and the number `1`, the element `3`), the cells of the steps are
/// `718 + 4 * 71 + 52 + 48 + 3 * 439 = 2419`. `Hq = 3 * 2419 + 2^40 + 3 * 1 * (3 + 3)`, the bound
/// is 9.
#[test]
fn the_room_of_a_map_by_hand() {
    let (program, annotations) = mapping(1);
    let shared = Shared::new(&program, &annotations, &limits());
    let sup = test_supplied_reads(
        &program,
        &annotations,
        &shared.occs,
        &shared.frames,
        limits().rows,
    );
    let members = member_counts(&program, &annotations, 10, &sup);
    assert!(same(lookup(&members, 0, 2), 1, 4, 2, 1, 2, 2));
    let room = query_room(&program, &annotations, &shared.occs, &shared.frames, 10);
    let v = h0(9) + 3 * 2419 + (1 << 40) + 18;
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
/// `supplied`, `⟨1, 11, 11, 1, 1, 0⟩`, with the `given`: `⟨1, 11, 11, 2, 1, 0⟩`; `z` is
/// `⟨1, 4, 2, 1, 2, 2⟩`.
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
///   17 * 21 = 5892`; `rrOne = 1 + 1`, `rr = 21 + 20 + 20`, it materializes `20 * (1 + 4) = 100`
///   (`rrfaE = 2 + 2`: its `rrOne` and its families, `1 + el * fe = 2`).
///
/// So the cells are `9343`; with the runs `1 + rrOne` (the `given` `2`, the `map` `4`, the list and
/// the number `1`, the element `3`), `Hq0 = 3 * (2 * 183 + 4 * 1344 + 964 + 960 + 3 * 5892) =
/// 3 * 25342`, and the bound is `1 + 81 = 82`. The rows on a key of 1 are `rho = 1`, so
/// `Kd = 2 + 2 * 2 = 6`; `rootsMet 1 = 3 * 1 * 1`; `Hpath = 3 * (3 * 6 + 4) = 66`;
/// `Hglob = 3 * 1 * 4 + 3 * 20 * 4 + 3 * ((1 + 1) * 6) + (1 + 0) * 3 * 1 = 291` (per root met,
/// `rho + 1` keys of the edges to it of at most `Kd` parts, and per instance of its own region, here
/// the instance of 1 alone, the keys below the root at a `given`, with `bmax = 0`).
///
/// The region of a root of 1 (`regionFrames = [0, 1]`, `reg = true`): the `map` `F = 1`, `R = 1 * 2`:
/// `40 + 15 + 16 = 71`; the list `52`; the number `48`; the element `F = 1 * (2 + 1) = 3`, abstract
/// frames `[⟨1, 1 * 1⟩]`: `3 * (93 + 12 + 12) + 3 * 1 * 39 + 18 * (3 + 1) + 17 * 3 = 591`. So
/// `regC = 762 + regB`, `regB = 1 + 1 + 1 + 3 = 6`, and `Hren = 3 * 3 * 768 = 6912`. The walk with
/// the frames of the program instead gives the element `F = 2` and `439` (as in
/// `the_room_of_a_map_by_hand`), `Hren = 9 * 615`.
///
/// The renamer adds at most `1 + 3 * Kd P (rhoMax P A N) = 1 + 3 * 6 = 19` cells per entry of its
/// memo (`rhoMax = 1`), so its cells are `6912 * 19 = 131328`.
///
/// `Hq = 76026 + 2^40 + 66 + 131328 + 291`, no unit; the room is `V * 96`, `V = H0 82 + Hq`. The
/// region counts the cells of one run (`Occ.cells`): a swap copies records, not runs.
#[test]
fn the_room_of_a_region_by_hand() {
    let (program, annotations) = rows_of_a_map();
    let shared = Shared::new(&program, &annotations, &limits());
    let sup = test_supplied_reads(
        &program,
        &annotations,
        &shared.occs,
        &shared.frames,
        limits().rows,
    );
    let members = member_counts(&program, &annotations, 10, &sup);
    assert!(same(lookup(&members, 0, 0), 1, 11, 11, 2, 1, 0));
    assert!(same(lookup(&members, 1, 0), 1, 4, 2, 1, 2, 2));
    let room = query_room(&program, &annotations, &shared.occs, &shared.frames, 10);
    let v = h0(82) + 76026 + (1 << 40) + 66 + 6912 * 19 + 291;
    assert_eq!(room, v * 96);
}

/// The root 0 with `m` members `given` lists of rows of 1 (labels `0..m`) and `q` numbers `2, 3, ..`
/// (labels `m..m + q`); 1 with `z = map [1] with the element` (label 0), as in `rows_of_a_map`; and
/// `k` definitions with no member, which the root does not reach (no frame). The evidence of each
/// `given` has the length and total `rows` (`Program.TotalOk`).
fn rows_numbers_and_definitions(
    rows: usize,
    m: usize,
    q: usize,
    k: usize,
) -> (Program, Annotations) {
    let mut exprs = Exprs::new();
    let mut nodes = Vec::new();
    let mut members = Vec::new();
    let mut root_members = Vec::new();
    let mut l = 0;
    while l < m {
        let e = exprs.intern(Node::Given(l, None));
        nodes.push(ann(0, rows, rows, &[]));
        root_members.push(Member {
            label: l,
            ty: Ty::List(Elem::Row(1)),
            about: 0,
            expr: e,
        });
        members.push(MemberAnn {
            definition: 0,
            label: l,
            root: e,
        });
        l += 1;
    }
    let mut j = 0;
    while j < q {
        let e = exprs.intern(Node::Number(from_i64(j as i64 + 2)));
        nodes.push(ann(0, 0, 0, &[]));
        root_members.push(Member {
            label: m + j,
            ty: Ty::Elem(Elem::Number),
            about: 0,
            expr: e,
        });
        members.push(MemberAnn {
            definition: 0,
            label: m + j,
            root: e,
        });
        j += 1;
    }
    let one = exprs.intern(Node::Number(from_i64(1)));
    nodes.push(ann(0, 0, 0, &[]));
    let list = exprs.intern(Node::List(vec![one], Elem::Number));
    nodes.push(ann(1, 1, 1, &[one]));
    let element = exprs.intern(Node::Binder(0));
    nodes.push(ann(1, 0, 0, &[]));
    let map = exprs.intern(Node::Map(list, element));
    nodes.push(ann(2, 1, 1, &[list, element]));
    members.push(MemberAnn {
        definition: 1,
        label: 0,
        root: map,
    });
    let mut definitions = vec![
        Definition {
            members: root_members,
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
    let mut i = 0;
    while i < k {
        definitions.push(Definition {
            members: Vec::new(),
            key: Vec::new(),
            tables: Vec::new(),
        });
        i += 1;
    }
    let program = Program {
        exprs,
        definitions,
        measures: Vec::new(),
        root: 0,
    };
    let annotations = Annotations {
        nodes,
        members,
        sizes: Vec::new(),
        unit_ranks: Vec::new(),
    };
    (program, annotations)
}

/// The room of `rows_numbers_and_definitions` with `N = rows`.
fn room_of(rows: usize, m: usize, q: usize, k: usize) -> u128 {
    let (program, annotations) = rows_numbers_and_definitions(rows, m, q, k);
    let limits = Limits { steps: 100, rows };
    let shared = Shared::new(&program, &annotations, &limits);
    query_room(&program, &annotations, &shared.occs, &shared.frames, rows)
}

/// The rows of the two programs below: `N = 2540761`. The cells of the steps count every run of
/// the step at a place (`Occ.runs`): with them, one row more adds about `9.78e9` cells, more than
/// the one place a number adds, so the rows alone cannot put the room just inside; the definitions
/// the root does not reach set it per `6 * Hren + 8 * 1200` cells.
const ROWS: usize = 2540761;
/// The members `given` of rows of 1 in the root.
const ROW_MEMBERS: usize = 400;
/// The definitions the root does not reach.
const UNREACHED: usize = 344;

/// The renamer's cells (`Hren * (1 + 3 * Kd P (rhoMax P A N))` in `Room.Hq`) of
/// `rows_numbers_and_definitions` with `m = 400` and `k = 344`, besides the `Hren` the room counted
/// before them: each root of 1 has the region of `the_room_of_a_region_by_hand` (`regC = 768`), and
/// `rootsMet 1 = 3 * 400`, so `Hren = 3 * 1200 * 768 = 2764800`; the rows on a key are `rhoMax = 1`
/// and the definitions `2 + 344`, so `Kd = 2 + 2 * 346 = 694`, and the cells added are
/// `Hren * 3 * 694 = 5756313600`.
const RENAMER_KEY_CELLS: u128 = 2764800 * 3 * 694;

/// `rows_numbers_and_definitions` with no number: the room is `V * 96` with `V` 581136 cells
/// below `roomCap / 96` (`roomCap = 96 * (roomCap / 96) + 32`), so it holds, the renamer's cells per
/// entry of its memo included.
#[test]
fn the_room_holds_just_inside_with_the_renamer_cells() {
    let room = room_of(ROWS, ROW_MEMBERS, 0, UNREACHED);
    assert_eq!(room % 96, 0);
    assert!(room <= ROOM_CAP);
    assert_eq!(ROOM_CAP - room, 96 * 581136 + 32);
}

/// `rows_numbers_and_definitions` with one number: the number is one place more (`H0` grows by
/// `kHeap + 2 * (2 * bound + 1)`, `Hq` by its cells), and `V` is 1221575688 cells above
/// `roomCap / 96`, so the room passes `roomCap`. Without the renamer's cells per entry of its memo
/// (`RENAMER_KEY_CELLS`, 5756313600) it would hold: the planner rejects it because of them. One
/// definition more adds 2 to `Kd`, so `6 * Hren` to the renamer's cells, and
/// `3 * rootsMet * 2 + rootsMet * (rhoMax + 1) * 2` to `Hpath` and `Hglob`.
#[test]
fn the_room_rejects_by_the_renamer_cells() {
    let room = room_of(ROWS, ROW_MEMBERS, 1, UNREACHED);
    assert_eq!(room % 96, 0);
    assert!(room > ROOM_CAP);
    assert_eq!(room - ROOM_CAP, 96 * 1221575688 - 32);
    assert!(room - 96 * RENAMER_KEY_CELLS <= ROOM_CAP);
    let more = room_of(ROWS, ROW_MEMBERS, 1, UNREACHED + 1);
    assert_eq!(more - room, 96 * (6 * 2764800 + 10 * 1200));
}

#[test]
fn member_indexes_preserve_first_declarations_and_annotation_order() {
    use crate::plan::reports::Spot;
    let (mut program, mut annotations) = base();
    let members = &mut program.definitions[0].members;
    members.swap(0, 1);
    members[0].label = 91;
    members.push(Member {
        label: 91,
        ty: Ty::Elem(Elem::Number),
        about: 0,
        expr: 2,
    });
    annotations.members[1].label = 91;
    annotations.members.push(MemberAnn {
        definition: 0,
        label: 91,
        root: 0,
    });
    assert!(matches!(
        crate::plan::spots(&program).as_slice(),
        [
            Spot::Program,
            Spot::Definition(0),
            Spot::Member(0, 91),
            Spot::Member(0, 0)
        ]
    ));
    let keys = super::member_keys(&program, &annotations);
    assert_eq!(
        keys.iter()
            .map(|k| (k.member, k.label, k.rank))
            .collect::<Vec<_>>(),
        [(0, 91, 2), (1, 0, 0)]
    );
}
