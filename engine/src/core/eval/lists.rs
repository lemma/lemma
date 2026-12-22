//! The pure parts of the rules of ranges and lists: Lean `rangeOut`,
//! `endOut`, `memberOut`, `appendOut`, `keep`, `insertStable`, `sortThunks`, `foldOut`, `sumOut`,
//! `productOut`, `topOut`, `zeroOf`. A value is the id of a heap cell; `None` is the case in
//! which the Lean definition is `none` (a typed program never reaches it).

use crate::eval::cells::{
    is_bool_value, list_len, try_element, try_operand_of, try_value_of_operand, value_bool,
    value_of_operand, OperandBuffer, RowBuffer,
};
use crate::eval::context::Ctx;
use crate::eval::heap::{Cell, Heap, MeasDraft, Requirement};
use crate::eval::orders::{of_one_kind, ordered_range, try_op_cmp, try_sorted_positions};
use crate::eval::outcome::Outcome;
use crate::eval::outcomes::{
    applied_to, cause_requirement, raise, try_applied_to, try_cause_requirement, try_raise_empty,
    try_raise_primitive,
};
use crate::eval::steps::ListBuffer;
use crate::eval::storage::{Stop, Storage};
use crate::ir::syntax::{Elem, Meas, Op};
use crate::math::orders::Order;
use crate::math::rationals::{self, Rational};
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::types::copied;
use crate::primitives::{try_binary, Applied, Cause, Operand};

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
    match try_membership(&mut Direct, heap, vs) {
        Ok(Some(holds)) => Some(Outcome::Val(value_bool(heap, holds))),
        Ok(None) => None,
        Err(_) => panic!("BUG: direct membership requires representable products"),
    }
}

pub(super) fn try_membership<M: TableBuffer<u32>>(
    host: &mut M,
    heap: &Heap,
    vs: &[usize],
) -> Result<Option<bool>, Stop> {
    if vs.len() != 2 {
        return Ok(None);
    }
    let ends = match &heap.cells[vs[1]] {
        Cell::Range(lo, hi) => Some((*lo, *hi)),
        _ => None,
    };
    match ends {
        None => Ok(None),
        Some((lo, hi)) => match (
            try_op_cmp(host, heap, lo, vs[0])?,
            try_op_cmp(host, heap, vs[0], hi)?,
        ) {
            (Some(a), Some(b)) => Ok(Some(
                !matches!(a, Order::Greater) && matches!(b, Order::Less),
            )),
            _ => Ok(None),
        },
    }
}

/// Two lists, one after the other, each read in place (a table as the list of its rows): Lean
/// `appendOut`.
pub fn append_out(heap: &mut Heap, vs: &[usize]) -> Option<Outcome> {
    match try_append_out(heap, vs, &mut Direct) {
        Ok(out) => out,
        Err(_) => panic!("BUG: direct append must fit its two lists"),
    }
}

pub(super) fn try_append_out<M: RowBuffer + ListBuffer>(
    heap: &mut Heap,
    vs: &[usize],
    host: &mut M,
) -> Result<Option<Outcome>, Stop> {
    if vs.len() != 2 {
        return Ok(None);
    }
    let a = vs[0];
    let b = vs[1];
    match (list_len(heap, a), list_len(heap, b)) {
        (Some(m), Some(n)) => {
            let count = match m.checked_add(n) {
                Some(length) => length,
                None => return Err(Stop::Index),
            };
            let empty = host.fresh(count)?;
            let left = append_items(heap, a, m, empty, host)?;
            let all = append_items(heap, b, n, left, host)?;
            Ok(Some(Outcome::Val(host.list(heap, &all)?)))
        }
        _ => Ok(None),
    }
}

/// The destination already has room for both inputs. A table contributes
/// a ready thunk for each row, and a list retains the original thunk IDs.
fn append_items<M: RowBuffer>(
    heap: &mut Heap,
    operand: usize,
    count: usize,
    mut items: Vec<usize>,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut i = 0;
    loop {
        if i >= count {
            return Ok(items);
        }
        items.push(try_element(heap, operand, i, host)?);
        i += 1;
    }
}

/// The elements whose condition is true: Lean `keep`.
pub fn keep(heap: &Heap, ts: &[usize], vs: &[usize], mut kept: Vec<usize>) -> Vec<usize> {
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
    match try_sort_thunks(heap, descending, ts, ks, &mut Direct) {
        Ok(sorted) => sorted,
        Err(_) => panic!("BUG: direct sorting cannot stop"),
    }
}

pub(super) fn try_sort_thunks<M: TableBuffer<u32> + TableBuffer<usize>>(
    heap: &Heap,
    descending: bool,
    ts: &[usize],
    ks: &[usize],
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    if of_one_kind(heap, ks) {
        merge_sort_thunks(heap, descending, ts, ks, host)
    } else {
        panic!("BUG: the keys of a sort are of one ordered type")
    }
}

/// The stable merge sort of `sort_thunks`, for keys of one kind.
fn merge_sort_thunks<M: TableBuffer<u32> + TableBuffer<usize>>(
    heap: &Heap,
    descending: bool,
    ts: &[usize],
    ks: &[usize],
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let n = if ts.len() < ks.len() {
        ts.len()
    } else {
        ks.len()
    };
    let order = try_sorted_positions(heap, descending, &ks[0..n], host)?;
    let mut sorted = host.fresh(n)?;
    let mut k = 0;
    while k < n {
        sorted.push(ts[order[k]]);
        k += 1;
    }
    Ok(sorted)
}

pub(super) trait FoldBuffer: OperandBuffer + TableBuffer<(usize, i64)> {
    fn first(&mut self, heap: &Heap, op: Op, ids: &[usize]) -> Result<Applied, Stop>;
    fn publish(&mut self, heap: &mut Heap, value: Operand) -> Result<usize, Stop>;
    fn fault(
        &mut self,
        heap: &mut Heap,
        op: Op,
        ids: &[usize],
        cause: Cause,
    ) -> Result<Requirement, Stop>;
    fn reject(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        frame: usize,
        req: Requirement,
    ) -> Result<Outcome, Stop>;
}

impl FoldBuffer for Direct {
    fn first(&mut self, heap: &Heap, op: Op, ids: &[usize]) -> Result<Applied, Stop> {
        Ok(applied_to(heap, op, ids))
    }

    fn publish(&mut self, heap: &mut Heap, value: Operand) -> Result<usize, Stop> {
        Ok(value_of_operand(heap, value))
    }

    fn fault(
        &mut self,
        heap: &mut Heap,
        op: Op,
        ids: &[usize],
        cause: Cause,
    ) -> Result<Requirement, Stop> {
        Ok(cause_requirement(heap, op, ids, cause))
    }

    fn reject(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        frame: usize,
        req: Requirement,
    ) -> Result<Outcome, Stop> {
        Ok(raise(ctx, heap, frame, req))
    }
}

impl<M: Storage> FoldBuffer for M {
    fn first(&mut self, heap: &Heap, op: Op, ids: &[usize]) -> Result<Applied, Stop> {
        try_applied_to(heap, op, ids, self)
    }

    fn publish(&mut self, heap: &mut Heap, value: Operand) -> Result<usize, Stop> {
        try_value_of_operand(heap, value, self)
    }

    fn fault(
        &mut self,
        heap: &mut Heap,
        op: Op,
        ids: &[usize],
        cause: Cause,
    ) -> Result<Requirement, Stop> {
        try_cause_requirement(heap, op, ids, cause, self)
    }

    fn reject(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        frame: usize,
        req: Requirement,
    ) -> Result<Outcome, Stop> {
        match req {
            Requirement::ListNotEmpty => try_raise_empty(ctx, heap, frame, self),
            _ => try_raise_primitive(ctx, heap, frame, &req, self),
        }
    }
}

/// Keep the accumulator in place while reading the next value.
fn try_fold_step<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    heap: &Heap,
    op: Op,
    acc: &Operand,
    v: usize,
    host: &mut M,
) -> Result<Applied, Stop> {
    match try_operand_of(heap, v, host)? {
        None => Ok(Applied::Undefined),
        Some(y) => try_binary(host, op, acc, &y),
    }
}

/// A left fold of a primitive, the first failing step being the outcome: Lean `foldOut`. The
/// accumulator stays what the primitive made and only the result is a value of the heap; it is
/// one only when a step fails, for the requirement that names it.
fn try_fold_out<M: FoldBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    op: Op,
    acc: usize,
    vs: &[usize],
    host: &mut M,
) -> Result<Option<Outcome>, Stop> {
    let mut made: Option<Operand> = None;
    let mut i = 0;
    while i < vs.len() {
        let applied = match &made {
            None => host.first(heap, op, &[acc, vs[i]])?,
            Some(m) => try_fold_step(heap, op, m, vs[i], host)?,
        };
        match applied {
            Applied::Done(r) => made = Some(r),
            Applied::Fault(cause) => {
                let a = match made {
                    None => acc,
                    Some(m) => host.publish(heap, m)?,
                };
                let req = host.fault(heap, op, &[a, vs[i]], cause)?;
                return Ok(Some(host.reject(ctx, heap, frame, req)?));
            }
            Applied::Undefined => return Ok(None),
        }
        i += 1;
    }
    Ok(Some(Outcome::Val(match made {
        None => acc,
        Some(m) => host.publish(heap, m)?,
    })))
}

/// The zero of the type of a sum: Lean `zeroOf`.
fn zero_of<M: OperandBuffer>(
    heap: &mut Heap,
    ty: &Elem,
    host: &mut M,
) -> Result<Option<usize>, Stop> {
    Ok(Some(match ty {
        Elem::Number => host.number(heap, &rationals::zero())?,
        Elem::Measure(Meas::Ratio) => host.amount(heap, &rationals::zero(), MeasDraft::Ratio)?,
        Elem::Measure(Meas::Dimension(d)) => {
            host.amount(heap, &rationals::zero(), MeasDraft::Dimension(d))?
        }
        _ => return Ok(None),
    }))
}

/// A sum: the fold of `add` from the zero of its type: Lean `sumOut`.
pub fn sum_out(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    ty: &Elem,
    vs: &[usize],
) -> Option<Outcome> {
    copied(try_sum_out(ctx, heap, frame, ty, vs, &mut Direct))
}

pub(super) fn try_sum_out<M: FoldBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    ty: &Elem,
    vs: &[usize],
    host: &mut M,
) -> Result<Option<Outcome>, Stop> {
    match zero_of(heap, ty, host)? {
        None => Ok(None),
        Some(z) => try_fold_out(ctx, heap, frame, Op::Add, z, vs, host),
    }
}

/// A product: the fold of `mul`, a violation for an empty list: Lean `productOut`.
pub fn product_out(ctx: Ctx, heap: &mut Heap, frame: usize, vs: &[usize]) -> Option<Outcome> {
    copied(try_product_out(ctx, heap, frame, vs, &mut Direct))
}

pub(super) fn try_product_out<M: FoldBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    vs: &[usize],
    host: &mut M,
) -> Result<Option<Outcome>, Stop> {
    if vs.is_empty() {
        Ok(Some(host.reject(
            ctx,
            heap,
            frame,
            Requirement::ListNotEmpty,
        )?))
    } else {
        try_fold_out(ctx, heap, frame, Op::Mul, vs[0], &vs[1..vs.len()], host)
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

/// The first elements, so many as a whole number of at least zero says: Lean `topOut`.
/// The count is read first, and only the thunks that are kept are taken from the list.
pub fn top_out(ctx: Ctx, heap: &mut Heap, frame: usize, vs: &[usize]) -> Option<Outcome> {
    match try_top_out(ctx, heap, frame, vs, &mut Direct) {
        Ok(out) => out,
        Err(_) => panic!("BUG: a direct prefix fits its input list"),
    }
}

pub(super) trait TopBuffer: RowBuffer + ListBuffer + TableBuffer<u32> {
    fn count_whole(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        frame: usize,
        value: usize,
    ) -> Result<Outcome, Stop>;
}

impl TopBuffer for Direct {
    fn count_whole(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        frame: usize,
        value: usize,
    ) -> Result<Outcome, Stop> {
        Ok(raise(ctx, heap, frame, Requirement::CountWhole(value)))
    }
}

impl<M: Storage> TopBuffer for M {
    fn count_whole(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        frame: usize,
        value: usize,
    ) -> Result<Outcome, Stop> {
        crate::eval::outcomes::try_raise_count(ctx, heap, frame, value, self)
    }
}

/// A count larger than the index range still selects just the original list.
fn prefix_length(count: Count, len: usize) -> Option<usize> {
    match count {
        Count::Not => None,
        Count::Some(n) => Some(if n < len { n } else { len }),
        Count::More => Some(len),
    }
}

pub(super) fn try_top_out<M: TopBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    vs: &[usize],
    host: &mut M,
) -> Result<Option<Outcome>, Stop> {
    if vs.len() != 2 {
        return Ok(None);
    }
    let count = vs[1];
    let q = match &heap.cells[count] {
        Cell::Num(x) => heap.try_rational(*x, host)?,
        _ => return Ok(None),
    };
    let list = vs[0];
    let len = match list_len(heap, list) {
        Some(n) => n,
        None => return Ok(None),
    };
    match prefix_length(count_of(&q), len) {
        None => Ok(Some(host.count_whole(ctx, heap, frame, count)?)),
        Some(n) => {
            let empty = host.fresh(n)?;
            let items = append_items(heap, list, n, empty, host)?;
            Ok(Some(Outcome::Val(host.list(heap, &items)?)))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{append_out, merge_sort_thunks, sort_thunks, try_fold_out, Direct};
    use crate::eval::cells::{make_frame, make_instance, thunk_pending, thunk_ready, value_inst};
    use crate::eval::context::{Ctx, Prepared};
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
                merge_sort_thunks(&heap, descending, &ts, &ks, &mut super::Direct).unwrap(),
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
        Prepared::new(program, annotations).expect("BUG: the machine has room for the program")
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
            match apply_primitive(heap, op, &[acc, vs[i]]) {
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
            let new = try_fold_out(ctx, &mut heap, frame, op, acc, &vs, &mut Direct).unwrap();
            let old = fold_by_values(ctx, &mut heap, frame, op, acc, &vs);
            assert!(same_outcome(new, old));
            trial += 1;
        }
    }

    #[test]
    fn appending_a_table_twice_resumes_after_each_refused_row_or_result_write() {
        use crate::eval::cells::{element, list_len, path_push};
        use crate::eval::heap::Seg;
        use crate::eval::storage::{Reservations, Stop};

        let setup = || {
            let mut heap = Heap::new();
            let mut rows = Vec::new();
            let mut keys = Vec::new();
            for position in 1..=19 {
                let path = path_push(&mut heap, 0, Seg::Position(position));
                let instance = make_instance(&mut heap, 0, path, Vec::new());
                rows.push(Row {
                    instance,
                    key_start: keys.len(),
                    key_len: 1,
                });
                keys.push(number(&mut heap, position as i64, 1));
            }
            let table = heap.intern(Draft::Keyed(&rows, &keys));
            (heap, table)
        };
        let (mut reference, table) = setup();
        let Some(Outcome::Val(expected)) = append_out(&mut reference, &[table, table]) else {
            panic!("two tables must give a list")
        };
        let (mut heap, table) = setup();
        let mut host = Reservations {
            grants: usize::MAX,
            sizes: Vec::new(),
        };
        let Ok(Some(Outcome::Val(actual))) =
            super::try_append_out(&mut heap, &[table, table], &mut host)
        else {
            panic!("both inputs fit the initial grant")
        };
        assert_eq!(actual, expected);
        assert_eq!(list_len(&heap, actual), Some(38));
        assert_eq!(host.sizes[0], 38);
        assert!(host.sizes.len() > 2);
        for grants in 0..host.sizes.len() {
            let (mut heap, table) = setup();
            let mut partial = Reservations {
                grants,
                sizes: Vec::new(),
            };
            assert!(matches!(
                super::try_append_out(&mut heap, &[table, table], &mut partial),
                Err(Stop::Refused)
            ));
            assert_eq!(partial.sizes, host.sizes[..=grants]);
            partial.grants = usize::MAX;
            let Ok(Some(Outcome::Val(retried))) =
                super::try_append_out(&mut heap, &[table, table], &mut partial)
            else {
                panic!("retry must finish when all allocations are granted")
            };
            assert_eq!(retried, expected);
            for k in 0..38 {
                assert_eq!(
                    element(&mut heap, retried, k),
                    element(&mut reference, table, k % 19)
                );
            }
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
