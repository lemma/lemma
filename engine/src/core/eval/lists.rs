//! The pure parts of the rules of ranges and lists: Lean `rangeOut`,
//! `endOut`, `memberOut`, `appendOut`, `keep`, `insertStable`, `sortThunks`, `foldOut`, `sumOut`,
//! `productOut`, `topOut`, `zeroOf`. A value is the id of a heap cell; `None` is the case in
//! which the Lean definition is `none` (a typed program never reaches it).

use crate::eval::cells::{
    as_list_prefix, element, is_bool_value, list_len, operand_of, value_bool, value_of_operand,
};
use crate::eval::context::Ctx;
use crate::eval::copies::{copy_dimension, copy_words, two_ids};
use crate::eval::heap::{number_draft, Cell, Draft, Heap, MeasDraft, Requirement};
use crate::eval::orders::{of_one_kind, op_cmp, ordered_range, sorted_positions};
use crate::eval::outcome::Outcome;
use crate::eval::outcomes::{applied_to, cause_requirement, raise};
use crate::ir::syntax::{Elem, Meas, Op};
use crate::math::orders::Order;
use crate::math::radical_order;
use crate::math::rationals::{self, Rational};
use crate::primitives::{apply, Applied, Operand, Sc};

/// A range of two values: Lean `rangeOut`.
pub fn range_out(heap: &mut Heap, vs: &[usize]) -> Option<Outcome> {
    if vs.len() == 2 {
        Some(Outcome::Val(ordered_range(heap, vs[0], vs[1])))
    } else {
        None
    }
}

/// The end of a range: Lean `endOut`.
pub fn end_out(heap: &Heap, upper: bool, vs: &[usize]) -> Option<Outcome> {
    if vs.len() == 1 {
        match &heap.cells[vs[0]] {
            Cell::Range(lo, hi) => Some(Outcome::Val(if upper { *hi } else { *lo })),
            _ => None,
        }
    } else {
        None
    }
}

/// Whether a value of an operand is in a range: Lean `memberOut`.
pub fn member_out(heap: &mut Heap, vs: &[usize]) -> Option<Outcome> {
    if vs.len() != 2 {
        return None;
    }
    let ends = match &heap.cells[vs[1]] {
        Cell::Range(lo, hi) => Some((*lo, *hi)),
        _ => None,
    };
    match ends {
        None => None,
        Some((lo, hi)) => match (op_cmp(heap, lo, vs[0]), op_cmp(heap, vs[0], hi)) {
            (Some(a), Some(b)) => {
                let holds = !matches!(a, Order::Greater) && matches!(b, Order::Less);
                Some(Outcome::Val(value_bool(heap, holds)))
            }
            _ => None,
        },
    }
}

/// Two lists, one after the other, each read in place (a table as the list of its rows): Lean
/// `appendOut`.
pub fn append_out(heap: &mut Heap, vs: &[usize]) -> Option<Outcome> {
    if vs.len() != 2 {
        return None;
    }
    match (list_len(heap, vs[0]), list_len(heap, vs[1])) {
        (Some(m), Some(n)) => {
            let mut thunks = Vec::new();
            let mut i = 0;
            while i < m {
                thunks.push(element(heap, vs[0], i));
                i += 1;
            }
            let mut j = 0;
            while j < n {
                thunks.push(element(heap, vs[1], j));
                j += 1;
            }
            Some(Outcome::Val(heap.intern(Draft::List(&thunks))))
        }
        _ => None,
    }
}

/// The elements whose condition is true: Lean `keep`.
pub fn keep(heap: &Heap, ts: &[usize], vs: &[usize]) -> Vec<usize> {
    let mut kept = Vec::new();
    let mut i = 0;
    while i < ts.len() && i < vs.len() {
        if is_bool_value(heap, vs[i], true) {
            kept.push(ts[i]);
        }
        i += 1;
    }
    kept
}

/// The elements ordered by the operand values of their keys, equal keys keeping their order:
/// Lean `sortThunks`. When the keys are of one kind their order is total, and a stable merge
/// sort from runs of one, without recursion, gives the order of the fold of `insertStable`:
/// a run is merged with the run after it by taking the element of the later run only when the
/// key of the earlier one goes after it. The keys of a typed sort are values of one ordered type
/// (Lean `Typed.sort`, `Elem.Ordered`), so they are of one kind.
pub fn sort_thunks(heap: &Heap, descending: bool, ts: &[usize], ks: &[usize]) -> Vec<usize> {
    if of_one_kind(heap, ks) {
        merge_sort_thunks(heap, descending, ts, ks)
    } else {
        panic!("BUG: the keys of a sort are of one ordered type")
    }
}

/// The stable merge sort of `sort_thunks`, for keys of one kind.
fn merge_sort_thunks(heap: &Heap, descending: bool, ts: &[usize], ks: &[usize]) -> Vec<usize> {
    let n = if ts.len() < ks.len() {
        ts.len()
    } else {
        ks.len()
    };
    let order = sorted_positions(heap, descending, &ks[0..n]);
    let mut sorted = Vec::new();
    let mut k = 0;
    while k < n {
        sorted.push(ts[order[k]]);
        k += 1;
    }
    sorted
}

/// A copy of what a primitive made, to read it again: Lean `view (make sc d)` is `(sc, d)`.
fn copy_operand(x: &Operand) -> Operand {
    let sc = match &x.sc {
        Sc::Bool(b) => Sc::Bool(*b),
        Sc::Num(q) => Sc::Num(q.clone()),
        Sc::Radical(x) => Sc::Radical(x.clone()),
        Sc::Pair(x) => Sc::Pair(x.clone()),
        Sc::Ratio(q) => Sc::Ratio(q.clone()),
        Sc::Text(w) => Sc::Text(copy_words(w)),
    };
    Operand {
        sc,
        dimension: copy_dimension(&x.dimension),
    }
}

/// The step of a fold from what the steps before made and a value of the heap.
fn fold_step(heap: &Heap, op: Op, acc: &Operand, v: usize) -> Applied {
    match operand_of(heap, v) {
        None => Applied::Undefined,
        Some(y) => apply(op, &[copy_operand(acc), y]),
    }
}

/// A left fold of a primitive, the first failing step being the outcome: Lean `foldOut`. The
/// accumulator stays what the primitive made and only the result is a value of the heap; it is
/// one only when a step fails, for the requirement that names it.
pub fn fold_out(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    op: Op,
    acc: usize,
    vs: &[usize],
) -> Option<Outcome> {
    let mut made: Option<Operand> = None;
    let mut i = 0;
    while i < vs.len() {
        let applied = match &made {
            None => applied_to(heap, op, &two_ids(acc, vs[i])),
            Some(m) => fold_step(heap, op, m, vs[i]),
        };
        match applied {
            Applied::Done(r) => made = Some(r),
            Applied::Fault(cause) => {
                let a = match made {
                    None => acc,
                    Some(m) => value_of_operand(heap, m),
                };
                let req = cause_requirement(heap, op, &two_ids(a, vs[i]), cause);
                return Some(raise(ctx, heap, frame, req));
            }
            Applied::Undefined => return None,
        }
        i += 1;
    }
    match made {
        None => Some(Outcome::Val(acc)),
        Some(m) => Some(Outcome::Val(value_of_operand(heap, m))),
    }
}

/// The zero of the type of a sum: Lean `zeroOf`.
fn zero_of(heap: &mut Heap, ty: &Elem) -> Option<usize> {
    match ty {
        Elem::Number => Some(heap.intern(Draft::Num(number_draft(&rationals::zero())))),
        Elem::Measure(Meas::Ratio) => Some(heap.intern(Draft::Amount(
            number_draft(&rationals::zero()),
            MeasDraft::Ratio,
        ))),
        Elem::Measure(Meas::Dimension(d)) => Some(heap.intern(Draft::Amount(
            number_draft(&rationals::zero()),
            MeasDraft::Dimension(d),
        ))),
        _ => None,
    }
}

/// A sum: the fold of `add` from the zero of its type: Lean `sumOut`.
pub fn sum_out(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    ty: &Elem,
    vs: &[usize],
) -> Option<Outcome> {
    match zero_of(heap, ty) {
        None => None,
        Some(z) => fold_out(ctx, heap, frame, Op::Add, z, vs),
    }
}

/// A product: the fold of `mul`, a violation for an empty list: Lean `productOut`.
pub fn product_out(ctx: Ctx, heap: &mut Heap, frame: usize, vs: &[usize]) -> Option<Outcome> {
    if vs.is_empty() {
        Some(raise(ctx, heap, frame, Requirement::ListNotEmpty))
    } else {
        fold_out(ctx, heap, frame, Op::Mul, vs[0], &vs[1..vs.len()])
    }
}

/// How many elements a number asks for, when it is a whole number of at least zero.
enum Count {
    Not,
    Some(usize),
    More,
}

/// Whether a number is a whole number of at least zero, and how many.
fn count_of(q: &Rational) -> Count {
    if !rationals::is_integer(q) || rationals::is_negative(q) {
        Count::Not
    } else {
        match rationals::small_integer(q) {
            Some(n) => {
                if n <= usize::MAX as i128 {
                    Count::Some(n as usize)
                } else {
                    Count::More
                }
            }
            None => Count::More,
        }
    }
}

fn top_count(heap: &Heap, id: usize) -> Option<Count> {
    let q = match &heap.cells[id] {
        Cell::Radical(x, _) => {
            radical_order::as_rational(&radical_order::single(&super::exact::read(heap, *x)))
        }
        Cell::Pair(x, _) => radical_order::as_rational(&super::exact::read_pair(heap, *x)),
        Cell::Num(x) => Some(heap.rational(*x)),
        _ => return None,
    };
    match q {
        Some(q) => Some(count_of(&q)),
        None => Some(Count::Not),
    }
}

/// The first elements, so many as a whole number of at least zero says: Lean `topOut`.
/// The count is read first, and only the thunks that are kept are taken from the list.
pub fn top_out(ctx: Ctx, heap: &mut Heap, frame: usize, vs: &[usize]) -> Option<Outcome> {
    if vs.len() != 2 {
        return None;
    }
    match top_count(heap, vs[1]) {
        None => None,
        Some(count) => match list_len(heap, vs[0]) {
            None => None,
            Some(len) => {
                let wanted = match count {
                    Count::Not => {
                        return Some(raise(ctx, heap, frame, Requirement::CountWhole(vs[1])))
                    }
                    Count::Some(n) => n,
                    Count::More => len,
                };
                let first = as_list_prefix(heap, vs[0], wanted);
                Some(Outcome::Val(heap.intern(Draft::List(&first))))
            }
        },
    }
}

#[cfg(test)]
mod tests {
    use super::{append_out, fold_out, merge_sort_thunks, sort_thunks};
    use crate::eval::cells::{make_frame, make_instance, thunk_pending, thunk_ready, value_inst};
    use crate::eval::context::{Ctx, Prepared};
    use crate::eval::copies::two_ids;
    use crate::eval::heap::{number_draft, Draft, Heap, MeasDraft, Row};
    use crate::eval::orders::op_cmp;
    use crate::eval::outcome::Outcome;
    use crate::eval::outcomes::{apply_primitive, raise, Primitive};
    use crate::eval::request::Request;
    use crate::ir::annotations::Annotations;
    use crate::ir::program::{Definition, Exprs, Program};
    use crate::ir::syntax::Op;
    use crate::math::orders::Order;
    use crate::math::{naturals, rationals};

    /// The fold of `insertStable` of Lean `sortThunks`: the reference for the merge sort.
    fn insertion_sort_thunks(
        heap: &Heap,
        descending: bool,
        ts: &[usize],
        ks: &[usize],
    ) -> Vec<usize> {
        let mut sorted_keys: Vec<usize> = Vec::new();
        let mut sorted: Vec<usize> = Vec::new();
        let mut i = 0;
        while i < ts.len() && i < ks.len() {
            let mut at = 0;
            let mut passing = true;
            while passing && at < sorted.len() {
                let order = op_cmp(heap, sorted_keys[at], ks[i]);
                let after = if descending {
                    matches!(order, Some(Order::Less))
                } else {
                    matches!(order, Some(Order::Greater))
                };
                if after {
                    passing = false;
                } else {
                    at += 1;
                }
            }
            if at < sorted.len() {
                sorted_keys.insert(at, ks[i]);
                sorted.insert(at, ts[i]);
            } else {
                sorted_keys.push(ks[i]);
                sorted.push(ts[i]);
            }
            i += 1;
        }
        sorted
    }

    /// A sequence of numbers from a seed (xorshift), the same on every run.
    struct Seeds(u64);

    impl Seeds {
        fn next(&mut self, below: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % below
        }
    }

    fn number(heap: &mut Heap, n: i64, d: u64) -> usize {
        let q = rationals::ratio(
            n < 0,
            naturals::from_u64(n.unsigned_abs()),
            naturals::from_u64(d),
        );
        heap.intern(Draft::Num(number_draft(&q)))
    }

    fn amount(heap: &mut Heap, n: i64, dimension: &[(usize, i64)]) -> usize {
        let q = rationals::from_i64(n);
        heap.intern(Draft::Amount(
            number_draft(&q),
            MeasDraft::Dimension(dimension),
        ))
    }

    fn ratio(heap: &mut Heap, n: i64) -> usize {
        let q = rationals::from_i64(n);
        heap.intern(Draft::Amount(number_draft(&q), MeasDraft::Ratio))
    }

    fn huge(heap: &mut Heap) -> usize {
        let q = rationals::whole(false, naturals::power_of_two(32767));
        heap.intern(Draft::Num(number_draft(&q)))
    }

    fn text(heap: &mut Heap, w: &[u32]) -> usize {
        heap.intern(Draft::Text(w))
    }

    /// A key of a kind from a seed: 0 numbers and amounts, 1 ratios, 2 texts, 3 truth values.
    fn key(heap: &mut Heap, kind: u64, s: &mut Seeds) -> usize {
        let n = s.next(5) as i64 - 2;
        match kind {
            0 => {
                if s.next(2) == 0 {
                    number(heap, n, 1 + s.next(2))
                } else {
                    amount(heap, n, &[(1, 1)])
                }
            }
            1 => ratio(heap, n),
            2 => {
                let w = [s.next(3) as u32, s.next(2) as u32];
                let len = s.next(3) as usize;
                text(heap, &w[0..len])
            }
            _ => heap.intern(Draft::Bool(n > 0)),
        }
    }

    #[test]
    fn the_merge_sort_gives_the_order_of_the_insertion_sort() {
        let mut heap = Heap::new();
        let mut s = Seeds(88172645463325252);
        let mut trial = 0;
        while trial < 2000 {
            let n = s.next(40) as usize;
            let kind = s.next(4);
            let mut ks = Vec::new();
            let mut ts = Vec::new();
            let mut i = 0;
            while i < n {
                ks.push(key(&mut heap, kind, &mut s));
                ts.push(1000 + i);
                i += 1;
            }
            let descending = s.next(2) == 0;
            assert_eq!(
                merge_sort_thunks(&heap, descending, &ts, &ks),
                insertion_sort_thunks(&heap, descending, &ts, &ks)
            );
            assert_eq!(
                sort_thunks(&heap, descending, &ts, &ks),
                insertion_sort_thunks(&heap, descending, &ts, &ks)
            );
            trial += 1;
        }
    }

    #[test]
    #[should_panic(expected = "BUG: the keys of a sort are of one ordered type")]
    fn a_sort_of_keys_of_more_than_one_kind_is_a_bug() {
        let mut heap = Heap::new();
        let one = number(&mut heap, 1, 1);
        let word = text(&mut heap, &[1]);
        sort_thunks(&heap, false, &[1000, 1001], &[one, word]);
    }

    fn prepared() -> Prepared {
        let program = Program {
            exprs: Exprs::new(),
            definitions: vec![Definition {
                members: Vec::new(),
                key: Vec::new(),
                tables: Vec::new(),
            }],
            measures: Vec::new(),
            root: 0,
        };
        let annotations = Annotations {
            nodes: Vec::new(),
            members: Vec::new(),
            sizes: Vec::new(),
            unit_ranks: Vec::new(),
        };
        Prepared::new(program, annotations)
    }

    /// The fold as it was: every step interns its accumulator.
    fn fold_by_values(
        ctx: Ctx,
        heap: &mut Heap,
        frame: usize,
        op: Op,
        acc: usize,
        vs: &[usize],
    ) -> Option<Outcome> {
        let mut acc = acc;
        let mut i = 0;
        while i < vs.len() {
            match apply_primitive(heap, op, &two_ids(acc, vs[i])) {
                Primitive::Value(r) => acc = r,
                Primitive::Fails(req) => return Some(raise(ctx, heap, frame, req)),
                Primitive::Undefined => return None,
            }
            i += 1;
        }
        Some(Outcome::Val(acc))
    }

    fn same_outcome(a: Option<Outcome>, b: Option<Outcome>) -> bool {
        match (a, b) {
            (None, None) => true,
            (Some(Outcome::Val(x)), Some(Outcome::Val(y))) => x == y,
            (Some(Outcome::Violation(x)), Some(Outcome::Violation(y))) => x == y,
            _ => false,
        }
    }

    #[test]
    fn the_fold_of_numbers_gives_the_fold_of_values() {
        let prepared = prepared();
        let request = Request::new();
        let ctx = Ctx::new(&prepared, &request);
        let mut heap = Heap::new();
        let instance = make_instance(&mut heap, 0, 0, Vec::new());
        let frame = make_frame(&mut heap, instance, None);
        let mut s = Seeds(1181783497276652981);
        let mut trial = 0;
        while trial < 2000 {
            let n = s.next(12) as usize;
            let mut vs = Vec::new();
            let mut i = 0;
            while i < n {
                let v = match s.next(10) {
                    0 => huge(&mut heap),
                    1 => amount(&mut heap, s.next(9) as i64 - 4, &[(1, 1)]),
                    2 => amount(&mut heap, s.next(9) as i64 - 4, &[(1, 1), (2, -1)]),
                    3 => ratio(&mut heap, s.next(9) as i64 - 4),
                    4 => number(&mut heap, 0, 1),
                    _ => number(&mut heap, s.next(9) as i64 - 4, 1 + s.next(3)),
                };
                vs.push(v);
                i += 1;
            }
            let op = match s.next(3) {
                0 => Op::Add,
                1 => Op::Mul,
                _ => Op::Div,
            };
            let acc = number(&mut heap, s.next(5) as i64, 1);
            let new = fold_out(ctx, &mut heap, frame, op, acc, &vs);
            let old = fold_by_values(ctx, &mut heap, frame, op, acc, &vs);
            assert!(same_outcome(new, old));
            trial += 1;
        }
    }

    #[test]
    fn append_reads_its_lists_in_place() {
        let mut heap = Heap::new();
        let one = number(&mut heap, 1, 1);
        let a = thunk_ready(&mut heap, one);
        let b = thunk_pending(&mut heap, 3, 0);
        let first = heap.intern(Draft::List(&[a, b]));
        let i = make_instance(&mut heap, 0, 0, Vec::new());
        let j = make_instance(&mut heap, 0, 1, Vec::new());
        let rows = [
            Row {
                instance: i,
                key_start: 0,
                key_len: 1,
            },
            Row {
                instance: j,
                key_start: 1,
                key_len: 1,
            },
        ];
        let table = heap.intern(Draft::Keyed(&rows, &[one, one]));
        let out = append_out(&mut heap, &[first, table]);
        let vi = value_inst(&mut heap, i);
        let vj = value_inst(&mut heap, j);
        let ti = thunk_ready(&mut heap, vi);
        let tj = thunk_ready(&mut heap, vj);
        let expected = heap.intern(Draft::List(&[a, b, ti, tj]));
        assert!(matches!(out, Some(Outcome::Val(v)) if v == expected));
        assert!(append_out(&mut heap, &[first, one]).is_none());
    }

    #[test]
    fn top_counts_exact_cancellation_across_large_bases() {
        use crate::eval::cells::value_num;
        use crate::eval::heap::Cell;

        fn calculate(heap: &mut Heap, op: Op, args: &[usize]) -> usize {
            let Primitive::Value(v) = apply_primitive(heap, op, args) else {
                panic!("expected an exact arithmetic result")
            };
            v
        }

        let prepared = prepared();
        let request = Request::new();
        let ctx = Ctx::new(&prepared, &request);
        let mut heap = Heap::new();
        let instance = make_instance(&mut heap, 0, 0, Vec::new());
        let frame = make_frame(&mut heap, instance, None);
        let one = number(&mut heap, 1, 1);
        let item = thunk_ready(&mut heap, one);
        let list = heap.intern(Draft::List(&[item, item]));
        let empty = heap.intern(Draft::List(&[]));
        let first = heap.intern(Draft::List(&[item]));

        // Both roots are irrational. Their radicands' ratio needs 40,001 bits.
        let large = value_num(
            &mut heap,
            rationals::whole(false, naturals::power_of_two(20001)),
        );
        let small = value_num(
            &mut heap,
            rationals::ratio(false, naturals::one(), naturals::power_of_two(19999)),
        );
        let scale = value_num(
            &mut heap,
            rationals::whole(false, naturals::power_of_two(20000)),
        );
        let a = calculate(&mut heap, Op::Sqrt, &[large]);
        let b = calculate(&mut heap, Op::Sqrt, &[small]);
        let y = calculate(&mut heap, Op::Mul, &[scale, b]);
        let zero = calculate(&mut heap, Op::Sub, &[a, y]);
        assert!(matches!(heap.cells[zero], Cell::Pair(..)));
        let plus = calculate(&mut heap, Op::Add, &[a, one]);
        let count = calculate(&mut heap, Op::Sub, &[plus, y]);
        for (n, expected) in [(zero, empty), (count, first)] {
            let result = super::top_out(ctx, &mut heap, frame, &[list, n]);
            assert!(matches!(result, Some(Outcome::Val(v)) if v == expected));
        }
        let half = number(&mut heap, 1, 2);
        let below = calculate(&mut heap, Op::Sub, &[a, one]);
        let negative = calculate(&mut heap, Op::Sub, &[below, y]);
        let offset = calculate(&mut heap, Op::Add, &[a, half]);
        let fraction = calculate(&mut heap, Op::Sub, &[offset, y]);
        let sum = calculate(&mut heap, Op::Add, &[a, y]);
        for n in [a, negative, fraction, sum] {
            let result = super::top_out(ctx, &mut heap, frame, &[list, n]);
            let expected = raise(
                ctx,
                &mut heap,
                frame,
                crate::eval::heap::Requirement::CountWhole(n),
            );
            assert!(same_outcome(result, Some(expected)));
        }
    }

    #[test]
    fn top_counts_beyond_the_index_range_keep_the_whole_list() {
        let overflow = naturals::power_of_two(usize::BITS as usize);
        let max = naturals::subtract(&overflow, &naturals::small(1));
        assert!(matches!(
            super::count_of(&rationals::whole(false, max)),
            super::Count::Some(usize::MAX)
        ));
        assert!(matches!(
            super::count_of(&rationals::whole(false, overflow)),
            super::Count::More
        ));
    }
}
