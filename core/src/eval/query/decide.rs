//! The decisions of the query over one concrete list or table (design q5, revision 3, L.5): how
//! many conditions of `any`, `all` and `find` may be read, which elements `find` may find, and
//! which rows `lookup` may give. Each function is the Lean function of the same name in
//! `Specification/Ir/QueryAbs.lean`, one to one: `ARep.mayNot`, `ARep.mayBool`, `junctionReads`,
//! `findReads`, `foundAt`, `freeCandidate`, `placeMatches`, `lookupRow` (`partMatchesB` is
//! `orders::part_matches`).
//!
//! The list is the one list of a place that is not `Top`, so its element places differ by
//! position and are distinct places: each has its own rep, in the order of the elements. The key
//! places of a `lookup` are given once per distinct place (design L.4), with the index of its place
//! for every position of the key.

use crate::eval::heap::{Cell, Heap};
use crate::eval::orders::{part_matches, sc_cmp, sc_of};
use crate::eval::query::table::Rep;
use crate::math::orders::Order;
use crate::primitives::Sc;

/// Two booleans are equal (Aeneas has no model of `!=` on booleans).
fn b_is(x: bool, b: bool) -> bool {
    if x {
        b
    } else {
        !b
    }
}

/// The rep may have an outcome that is not the boolean `b` (`GetJunction.next`, `Finds.other`):
/// Lean `ARep.mayNot`.
pub fn may_not(heap: &Heap, b: bool, rep: &Rep) -> bool {
    match rep {
        Rep::Top(_) => true,
        Rep::Single(r) => match &heap.cells[*r] {
            Cell::Bool(x) => !b_is(*x, b),
            _ => true,
        },
        Rep::Plain(f, p) => *f || !p.is_empty(),
    }
}

/// The rep may be the boolean `b`: Lean `ARep.mayBool`.
pub fn may_bool(heap: &Heap, b: bool, rep: &Rep) -> bool {
    match rep {
        Rep::Top(_) => true,
        Rep::Single(r) => match &heap.cells[*r] {
            Cell::Bool(x) => *x == b,
            _ => false,
        },
        Rep::Plain(_, _) => false,
    }
}

/// The rep may be a violation (`Finds.other`): Lean `ARep.mayViolation`.
pub fn may_violation(rep: &Rep) -> bool {
    match rep {
        Rep::Top(_) => true,
        Rep::Single(_) => false,
        Rep::Plain(f, _) => *f,
    }
}

/// For every position `i` (and the end), whether a junction over the conditions from `i` on may
/// complete (`GetJunction`): the end is reached, or a condition may be the absorbing boolean, or
/// it may be another outcome and the rest may complete. Lean `junctionCompletes` of each suffix.
fn junction_completes(heap: &Heap, absorbing: bool, reps: &[Rep]) -> Vec<bool> {
    let mut c = vec![true; reps.len() + 1];
    let mut i = reps.len();
    while i > 0 {
        i -= 1;
        c[i] =
            may_bool(heap, absorbing, &reps[i]) || (may_not(heap, absorbing, &reps[i]) && c[i + 1]);
    }
    c
}

/// How many conditions of `any` (absorbing `true`) or `all` (absorbing `false`) may be read, from
/// the reps of the conditions of the elements in order: a condition is read in a witness that
/// completes, so the first when the junction may complete, and each next one while every earlier
/// one may be non-absorbing and the rest may complete. Lean `junctionReads`.
pub fn junction_reads(heap: &Heap, absorbing: bool, reps: &[Rep]) -> usize {
    let c = junction_completes(heap, absorbing, reps);
    let mut n = 0;
    let mut go = true;
    while go && n < reps.len() {
        if c[n] {
            go = may_not(heap, absorbing, &reps[n]);
            n += 1;
        } else {
            go = false;
        }
    }
    n
}

/// The reps of the conditions of a `find` and whether each element may be forced are one per
/// element.
fn check_forced(reps: &[Rep], forced: &[bool]) {
    if reps.len() != forced.len() {
        panic!("BUG: a find has one condition and one element per position");
    }
}

/// For every position `i` (and the end), whether a `find` over the conditions from `i` on may
/// complete (`Finds`): the end is reached, or a condition may be `true` and its element forced,
/// or it may be a violation, or it may be `false` and the rest may complete. Lean `findCompletes`
/// of each suffix.
fn find_completes(heap: &Heap, reps: &[Rep], forced: &[bool]) -> Vec<bool> {
    let mut c = vec![true; reps.len() + 1];
    let mut i = reps.len();
    while i > 0 {
        i -= 1;
        c[i] = (may_bool(heap, true, &reps[i]) && forced[i])
            || may_violation(&reps[i])
            || (may_bool(heap, false, &reps[i]) && c[i + 1]);
    }
    c
}

/// How many conditions of `find` may be read, from the reps of the conditions and whether each
/// element may be forced (a ready thunk, or a pending one whose place may have an outcome): a
/// condition is read in a witness that completes, so the first when the `find` may complete, and
/// each next one while every earlier one may be `false` and the rest may complete. Lean
/// `findReads`.
pub fn find_reads(heap: &Heap, reps: &[Rep], forced: &[bool]) -> usize {
    check_forced(reps, forced);
    let c = find_completes(heap, reps, forced);
    let mut n = 0;
    let mut go = true;
    while go && n < reps.len() {
        if c[n] {
            go = may_bool(heap, false, &reps[n]);
            n += 1;
        } else {
            go = false;
        }
    }
    n
}

/// The element at the position `k` (from 0) may be found (`AStep.found`, `ElemFrom.found`): every
/// earlier condition may be `false`, its own may be `true`, and it may be forced. Lean `foundAt`.
pub fn found_at(heap: &Heap, reps: &[Rep], forced: &[bool], k: usize) -> bool {
    check_forced(reps, forced);
    let mut all = true;
    let mut i = 0;
    while i < k && i < reps.len() {
        all = all && may_bool(heap, false, &reps[i]);
        i += 1;
    }
    all && k < reps.len() && may_bool(heap, true, &reps[k]) && forced[k]
}

/// Whether a value is a range.
fn is_range(heap: &Heap, value: usize) -> bool {
    matches!(heap.cells[value], Cell::Range(_, _))
}

/// The scalar that a key place that may be any value tries against its parts: the scalar of the
/// first part that is no range, if there is one, else the greatest lower end of the range parts
/// (design L.5). Lean `freeCandidate`.
pub fn free_candidate(heap: &Heap, parts: &[usize]) -> Option<Sc> {
    let mut point = None;
    let mut i = 0;
    while point.is_none() && i < parts.len() {
        if !is_range(heap, parts[i]) {
            point = Some(parts[i]);
        }
        i += 1;
    }
    match point {
        Some(v) => sc_of(heap, v),
        None => {
            let mut acc: Option<Sc> = None;
            let mut j = 0;
            while j < parts.len() {
                if let Cell::Range(lo, _) = heap.cells[parts[j]] {
                    acc = match (acc, sc_of(heap, lo)) {
                        (None, Some(l)) => Some(l),
                        (Some(a), Some(l)) => {
                            if matches!(sc_cmp(&a, &l), Some(Order::Less)) {
                                Some(l)
                            } else {
                                Some(a)
                            }
                        }
                        (a, None) => a,
                    };
                }
                j += 1;
            }
            acc
        }
    }
}

/// Every part matches the scalar.
fn all_match(heap: &Heap, parts: &[usize], x: &Sc) -> bool {
    let mut all = true;
    let mut i = 0;
    while all && i < parts.len() {
        all = part_matches(heap, parts[i], x);
        i += 1;
    }
    all
}

/// One key place, with the parts of a row's key read at it, may match: its one scalar matches
/// every part (`Single`), some scalar does (`Top`, decided by `free_candidate`), or it has no
/// value (`Plain`). A `Top` place with no part matches. Lean `placeMatches`.
pub fn place_matches(heap: &Heap, rep: &Rep, parts: &[usize]) -> bool {
    match rep {
        Rep::Top(_) => {
            parts.is_empty()
                || match free_candidate(heap, parts) {
                    Some(x) => all_match(heap, parts, &x),
                    None => false,
                }
        }
        Rep::Single(v) => match sc_of(heap, *v) {
            Some(x) => all_match(heap, parts, &x),
            None => false,
        },
        Rep::Plain(_, _) => false,
    }
}

/// A row of a concrete table, with the parts of its key, may be what `lookup` gives (design L.5):
/// every distinct key place (`places[g]`, the rep of the place with index `g`) matches the parts of
/// the key at the positions it is read at. `keys[i]` is the index of the place read at the position
/// `i` of the key. Lean `lookupRow`.
pub fn lookup_row(heap: &Heap, places: &[Rep], keys: &[usize], parts: &[usize]) -> bool {
    let mut all = keys.len() == parts.len();
    let mut g = 0;
    while all && g < places.len() {
        let mut at = Vec::new();
        let mut i = 0;
        while i < keys.len() {
            if keys[i] == g {
                at.push(parts[i]);
            }
            i += 1;
        }
        all = place_matches(heap, &places[g], &at);
        g += 1;
    }
    all
}

#[cfg(test)]
mod tests {
    //! Each decision against brute force over the choices of the world: one outcome per distinct
    //! place, every outcome of its rep, read in the order of the rule.

    use super::{
        find_reads, found_at, junction_reads, lookup_row, may_bool, may_not, may_violation,
    };
    use crate::eval::cells::{make_instance, value_bool, value_inst, value_num};
    use crate::eval::heap::{Draft, Heap};
    use crate::eval::orders::{ordered_range, part_matches};
    use crate::eval::query::table::{Parts, Rep};
    use crate::math::rationals::from_i64;
    use crate::primitives::Sc;

    /// One outcome of a condition place, as the rules read it.
    #[derive(Clone, Copy, PartialEq)]
    enum Out {
        True,
        False,
        /// A value that is no boolean.
        Other,
        Violation,
    }

    /// The reps of condition places used below, by number.
    const KINDS: usize = 8;

    fn rep_of(heap: &mut Heap, kind: usize) -> Rep {
        match kind {
            0 => Rep::Top(Parts::empty()),
            1 => Rep::Single(value_bool(heap, true)),
            2 => Rep::Single(value_bool(heap, false)),
            3 => Rep::Single(value_num(heap, from_i64(1))),
            4 => Rep::Plain(true, Parts::empty()),
            5 | 6 => {
                let i = make_instance(heap, 0, 0, Vec::new());
                let mut p = Parts::empty();
                p.insts.insert(value_inst(heap, i));
                Rep::Plain(kind == 6, p)
            }
            _ => Rep::empty(),
        }
    }

    /// The outcomes a rep of a kind stands for: `Top` has every boolean, a value that is no
    /// boolean and a violation.
    fn outs_of(kind: usize) -> Vec<Out> {
        match kind {
            0 => vec![Out::True, Out::False, Out::Other, Out::Violation],
            1 => vec![Out::True],
            2 => vec![Out::False],
            3 => vec![Out::Other],
            4 => vec![Out::Violation],
            5 => vec![Out::Other],
            6 => vec![Out::Other, Out::Violation],
            _ => Vec::new(),
        }
    }

    /// Every choice of one outcome per position (an empty rep gives `None`, no outcome).
    fn choices(kinds: &[usize]) -> Vec<Vec<Option<Out>>> {
        let mut all: Vec<Vec<Option<Out>>> = vec![Vec::new()];
        for k in kinds {
            let outs = outs_of(*k);
            let mut next = Vec::new();
            for c in &all {
                if outs.is_empty() {
                    let mut d = c.clone();
                    d.push(None);
                    next.push(d);
                }
                for o in &outs {
                    let mut d = c.clone();
                    d.push(Some(*o));
                    next.push(d);
                }
            }
            all = next;
        }
        all
    }

    /// The positions a junction reads in a complete witness (`GetJunction`): up to the first
    /// absorbing boolean or all; none when a place it reaches has no outcome.
    fn junction_world(absorbing: bool, kinds: &[usize]) -> usize {
        let hit = if absorbing { Out::True } else { Out::False };
        let mut most = 0;
        for c in choices(kinds) {
            let mut n = 0;
            let mut complete = true;
            while n < c.len() {
                match c[n] {
                    None => {
                        complete = false;
                        break;
                    }
                    Some(o) => {
                        n += 1;
                        if o == hit {
                            break;
                        }
                    }
                }
            }
            if complete && n > most {
                most = n;
            }
        }
        most
    }

    /// The positions `find` reads in a complete witness (`Finds`): `true` reads and stops when its
    /// element may be forced, `false` goes on, a violation stops, a value that is no boolean or no
    /// outcome has no rule.
    fn find_world(kinds: &[usize], forced: &[bool]) -> usize {
        let mut most = 0;
        for c in choices(kinds) {
            let mut n = 0;
            let mut complete = true;
            while n < c.len() {
                match c[n] {
                    Some(Out::False) => n += 1,
                    Some(Out::True) => {
                        complete = forced[n];
                        n += 1;
                        break;
                    }
                    Some(Out::Violation) => {
                        n += 1;
                        break;
                    }
                    Some(Out::Other) | None => {
                        complete = false;
                        break;
                    }
                }
            }
            if complete && n > most {
                most = n;
            }
        }
        most
    }

    /// `AStep.found`: each condition read on its own; every earlier may be `false`, `k` may be
    /// `true`, and its element may be forced.
    fn found_world(kinds: &[usize], forced: &[bool], k: usize) -> bool {
        choices(kinds).iter().any(|c| {
            k < c.len()
                && c[k] == Some(Out::True)
                && forced[k]
                && (0..k).all(|i| c[i] == Some(Out::False))
        })
    }

    /// A small generator, so that the cases are the same on every run.
    struct Lcg(u64);

    impl Lcg {
        fn below(&mut self, n: usize) -> usize {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((self.0 >> 33) as usize) % n
        }
    }

    /// Every list of kinds up to length 4, and random ones of length 5 and 6.
    fn cases(pool: &[usize]) -> Vec<Vec<usize>> {
        let mut out: Vec<Vec<usize>> = vec![Vec::new()];
        let mut layer: Vec<Vec<usize>> = vec![Vec::new()];
        for _ in 0..4 {
            let mut next = Vec::new();
            for c in &layer {
                for k in pool {
                    let mut d = c.clone();
                    d.push(*k);
                    next.push(d);
                }
            }
            out.extend(next.iter().cloned());
            layer = next;
        }
        let mut g = Lcg(7);
        for _ in 0..400 {
            let n = 5 + g.below(2);
            out.push((0..n).map(|_| pool[g.below(pool.len())]).collect());
        }
        out
    }

    fn reps_of(heap: &mut Heap, kinds: &[usize]) -> Vec<Rep> {
        kinds.iter().map(|k| rep_of(heap, *k)).collect()
    }

    #[test]
    fn may_not_and_may_bool_are_the_outcomes() {
        let mut heap = Heap::new();
        for k in 0..KINDS {
            let r = rep_of(&mut heap, k);
            let outs = outs_of(k);
            for b in [false, true] {
                let bo = if b { Out::True } else { Out::False };
                assert_eq!(
                    may_bool(&heap, b, &r),
                    outs.contains(&bo),
                    "kind {k} bool {b}"
                );
                assert_eq!(
                    may_violation(&r),
                    outs.contains(&Out::Violation),
                    "kind {k}"
                );
                assert_eq!(
                    may_not(&heap, b, &r),
                    outs.iter().any(|o| *o != bo),
                    "kind {k} not {b}"
                );
            }
        }
    }

    #[test]
    fn junction_reads_are_those_of_the_world() {
        let mut heap = Heap::new();
        let pool: Vec<usize> = (0..KINDS).collect();
        for kinds in cases(&pool) {
            let reps = reps_of(&mut heap, &kinds);
            for absorbing in [false, true] {
                assert_eq!(
                    junction_reads(&heap, absorbing, &reps),
                    junction_world(absorbing, &kinds),
                    "{kinds:?} absorbing {absorbing}"
                );
            }
        }
    }

    /// Whether each element may be forced: all of them, and a pattern of the generator.
    fn forced_cases(g: &mut Lcg, n: usize) -> Vec<Vec<bool>> {
        vec![vec![true; n], (0..n).map(|_| g.below(3) != 0).collect()]
    }

    #[test]
    fn find_reads_are_those_of_the_world() {
        let mut heap = Heap::new();
        let mut g = Lcg(3);
        let pool: Vec<usize> = (0..KINDS).collect();
        for kinds in cases(&pool) {
            let reps = reps_of(&mut heap, &kinds);
            for forced in forced_cases(&mut g, kinds.len()) {
                assert_eq!(
                    find_reads(&heap, &reps, &forced),
                    find_world(&kinds, &forced),
                    "{kinds:?} {forced:?}"
                );
            }
        }
    }

    #[test]
    fn found_positions_are_those_of_the_world() {
        let mut heap = Heap::new();
        let mut g = Lcg(5);
        let pool: Vec<usize> = (0..KINDS).collect();
        for kinds in cases(&pool) {
            let reps = reps_of(&mut heap, &kinds);
            for forced in forced_cases(&mut g, kinds.len()) {
                for k in 0..kinds.len() + 1 {
                    assert_eq!(
                        found_at(&heap, &reps, &forced, k),
                        found_world(&kinds, &forced, k),
                        "{kinds:?} {forced:?} at {k}"
                    );
                }
            }
        }
    }

    #[test]
    fn reads_end_where_no_witness_completes() {
        let mut heap = Heap::new();
        // a condition with no outcome after one that may absorb: only the first is read
        let reps = reps_of(&mut heap, &[0, 7]);
        assert_eq!(junction_reads(&heap, true, &reps), 1);
        // no witness completes at all
        let reps = reps_of(&mut heap, &[7]);
        assert_eq!(junction_reads(&heap, true, &reps), 0);
        // `find` over a number or an instance: no rule
        let reps = reps_of(&mut heap, &[3]);
        assert_eq!(find_reads(&heap, &reps, &[true]), 0);
        let reps = reps_of(&mut heap, &[0, 5]);
        assert_eq!(find_reads(&heap, &reps, &[true, true]), 1);
        // a `true` whose element has no outcome ends the witness; a violation completes it
        let reps = reps_of(&mut heap, &[1]);
        assert_eq!(find_reads(&heap, &reps, &[false]), 0);
        assert!(!found_at(&heap, &reps, &[false], 0));
        let reps = reps_of(&mut heap, &[0]);
        assert_eq!(find_reads(&heap, &reps, &[false]), 1);
    }

    #[test]
    #[should_panic(expected = "BUG: a find has one condition and one element per position")]
    fn a_find_has_one_element_per_condition() {
        let mut heap = Heap::new();
        let reps = reps_of(&mut heap, &[0, 0]);
        find_reads(&heap, &reps, &[true]);
    }

    #[test]
    fn one_thunk_twice_is_two_condition_places() {
        // A list that holds one thunk twice: its conditions are read at two positions, two
        // places, each with its own outcome. `any` may read both, `find` may find the second.
        let mut heap = Heap::new();
        let reps = reps_of(&mut heap, &[0, 0]);
        assert_eq!(junction_reads(&heap, true, &reps), 2);
        assert!(found_at(&heap, &reps, &[true, true], 1));
    }

    /// A part of a key: a point (`kind` 0), a range from `a` to `b` (`kind` 1), or a text.
    fn part(heap: &mut Heap, kind: usize, a: i64, b: i64) -> usize {
        match kind {
            0 => value_num(heap, from_i64(a)),
            1 => {
                let x = value_num(heap, from_i64(a));
                let y = value_num(heap, from_i64(b));
                ordered_range(heap, x, y)
            }
            _ => heap.intern(Draft::Text(&[97])),
        }
    }

    /// The scalars a key place may be in the world, enough to decide every key below: the whole
    /// numbers around the ends of the parts, and a text. `Top` may be any of them.
    fn world_scalars(heap: &Heap, rep: &Rep) -> Vec<Sc> {
        match rep {
            Rep::Top(_) => {
                let mut v: Vec<Sc> = (-1..14).map(|i| Sc::Num(from_i64(i))).collect();
                v.push(Sc::Text(vec![97]));
                v.push(Sc::Text(vec![98]));
                v
            }
            Rep::Single(r) => match crate::eval::orders::sc_of(heap, *r) {
                Some(x) => vec![x],
                None => Vec::new(),
            },
            Rep::Plain(_, _) => Vec::new(),
        }
    }

    /// `lookup` gives the row in the world: one scalar per distinct place, read at every
    /// position of that place, such that every part matches the scalar of its place.
    fn lookup_world(heap: &Heap, places: &[Rep], keys: &[usize], parts: &[usize]) -> bool {
        keys.len() == parts.len()
            && (0..places.len()).all(|g| {
                world_scalars(heap, &places[g]).iter().any(|x| {
                    (0..keys.len())
                        .filter(|i| keys[*i] == g)
                        .all(|i| part_matches(heap, parts[i], x))
                })
            })
    }

    #[test]
    fn lookup_rows_are_those_of_the_world() {
        let mut heap = Heap::new();
        let mut g = Lcg(11);
        let mut matched = 0;
        let mut twice = 0;
        for _ in 0..4000 {
            let n_places = 1 + g.below(3);
            let places: Vec<Rep> = (0..n_places)
                .map(|_| match g.below(5) {
                    0 | 1 => Rep::Top(Parts::empty()),
                    2 => Rep::Single(value_num(&mut heap, from_i64(g.below(12) as i64))),
                    3 => Rep::Single(heap.intern(Draft::Text(&[97]))),
                    _ => Rep::Plain(true, Parts::empty()),
                })
                .collect();
            // every place is read at a position, some at two or more
            let len = n_places + g.below(3);
            let mut keys: Vec<usize> = (0..n_places).collect();
            while keys.len() < len {
                keys.push(g.below(n_places));
            }
            let mut i = keys.len();
            while i > 1 {
                let j = g.below(i);
                keys.swap(i - 1, j);
                i -= 1;
            }
            let parts: Vec<usize> = (0..len)
                .map(|_| {
                    let kind = [0, 1, 1, 1, 2][g.below(5)];
                    let a = g.below(12) as i64;
                    let b = g.below(12) as i64;
                    part(&mut heap, kind, a, b)
                })
                .collect();
            let world = lookup_world(&heap, &places, &keys, &parts);
            assert_eq!(
                lookup_row(&heap, &places, &keys, &parts),
                world,
                "keys {keys:?}"
            );
            if world {
                matched += 1;
                if keys.len() > n_places {
                    twice += 1;
                }
            }
            // a key of another length gives no row
            assert!(!lookup_row(&heap, &places, &keys, &parts[1..]));
        }
        assert!(matched > 100 && twice > 20, "{matched} {twice}");
    }

    #[test]
    fn a_place_read_twice_has_one_scalar() {
        // `lookup t [x, x]`: one place at two positions. Ranges 1..5 and 3..8 share 3 and 4;
        // ranges 1..3 and 3..8 share no scalar, though each alone matches some.
        let mut heap = Heap::new();
        let top = [Rep::Top(Parts::empty())];
        let a = part(&mut heap, 1, 1, 5);
        let b = part(&mut heap, 1, 3, 8);
        let c = part(&mut heap, 1, 1, 3);
        assert!(lookup_row(&heap, &top, &[0, 0], &[a, b]));
        assert!(!lookup_row(&heap, &top, &[0, 0], &[c, b]));
        // two places, one for each position: each has its own scalar
        let two = [Rep::Top(Parts::empty()), Rep::Top(Parts::empty())];
        assert!(lookup_row(&heap, &two, &[0, 1], &[c, b]));
        // a point and a range at one place: the point is the candidate
        let p4 = part(&mut heap, 0, 4, 0);
        let p2 = part(&mut heap, 0, 2, 0);
        assert!(lookup_row(&heap, &top, &[0, 0], &[b, p4]));
        assert!(!lookup_row(&heap, &top, &[0, 0], &[b, p2]));
        // a fixed key read twice: its one value against both parts
        let four = value_num(&mut heap, from_i64(4));
        let fixed = [Rep::Single(four)];
        assert!(lookup_row(&heap, &fixed, &[0, 0], &[a, b]));
        assert!(!lookup_row(&heap, &fixed, &[0, 0], &[c, b]));
    }
}
