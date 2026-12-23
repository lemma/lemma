//! Tables with keys: Lean `Program.parseRows`, `keyPlaces`, `keyedOut`,
//! `lookupOut`, `conflictKeys`, `emptyParts`, `Distinct`.

use crate::eval::cells::{
    instance_definition, instance_of_value, value_inst, FrameBuffer, OperandBuffer,
};
use crate::eval::context::Ctx;
use crate::eval::copies::copy_ids;
use crate::eval::heap::mix;
use crate::eval::heap::{Cell, Draft, Heap, ReqDraft, Requirement, Row};
use crate::eval::orders::{mix_scalar, sc_kind, try_empty_part, try_op_cmp, try_sorted_positions};
use crate::eval::outcome::{Outcome, Place};
use crate::eval::outcomes::{merge_sources, raise, subject, try_subject};
use crate::eval::storage::{Stop, Storage};
use crate::eval::table::{IndexBuffer, KeyTable};
use crate::math::orders::Order;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::typing::Slot;

/// The number of members of the key of an instance: Lean `Program.keyLen`.
pub fn key_len(ctx: Ctx, heap: &Heap, instance: usize) -> usize {
    match ctx.definition(instance_definition(heap, instance)) {
        None => panic!("BUG: the instance of a key has its definition"),
        Some(definition) => definition.key.len(),
    }
}

/// The place of the member at a position of the key of an instance, one place at a time, so that
/// a rule that reads the members in order makes a frame only for the member it reads: Lean
/// `keyPlaces`.
pub fn key_place(ctx: Ctx, heap: &mut Heap, instance: usize, m: usize) -> Place {
    match try_key_place(ctx, heap, instance, m, &mut Direct) {
        Ok(place) => place,
        Err(_) => panic!("BUG: direct key placement cannot stop"),
    }
}

pub(super) fn try_key_place<M: FrameBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    instance: usize,
    m: usize,
    host: &mut M,
) -> Result<Place, Stop> {
    let d = instance_definition(heap, instance);
    match ctx.definition(d) {
        None => panic!("BUG: the instance of a key has its definition"),
        Some(definition) => match ctx.member_expr(d, definition.key[m]) {
            None => panic!("BUG: a member of a key is a member of the definition"),
            Some(expr) => {
                let frame = host.frame(heap, instance, Some(definition.key[m]))?;
                Ok(Place { frame, expr })
            }
        },
    }
}

/// The rows that a flat list of values is: an instance, then the parts of its key: Lean
/// `Program.parseRows`.
fn try_parse_rows<M: Slot<Row>>(
    ctx: Ctx,
    heap: &Heap,
    vs: &[usize],
    host: &mut M,
) -> Result<Option<Vec<Row>>, Stop> {
    let mut rows = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while ok && i < vs.len() {
        match instance_of_value(heap, vs[i]) {
            None => ok = false,
            Some(instance) => match ctx.definition(instance_definition(heap, instance)) {
                None => ok = false,
                Some(d) => {
                    let n = d.key.len();
                    if vs.len() - (i + 1) < n {
                        ok = false;
                    } else {
                        host.store(
                            &mut rows,
                            Row {
                                instance,
                                key_start: i + 1,
                                key_len: n,
                            },
                        )?;
                        i += 1 + n;
                    }
                }
            },
        }
    }
    Ok(if ok { Some(rows) } else { None })
}

/// The parts of the key of a row: its ids among the values of the table.
fn key_of<'a>(vs: &'a [usize], row: &Row) -> &'a [usize] {
    &vs[row.key_start..row.key_start + row.key_len]
}

/// The parts of a key that are ranges containing no value, after the parts found so far.
fn with_empty_parts<M: Slot<usize> + TableBuffer<u32>>(
    heap: &Heap,
    found: Vec<usize>,
    key: &[usize],
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut parts = found;
    let mut k = 0;
    while k < key.len() {
        if try_empty_part(heap, key[k], host)? {
            host.store(&mut parts, key[k])?;
        }
        k += 1;
    }
    Ok(parts)
}

/// The ranges that contain no value among the key parts of rows, in order: Lean `emptyParts`.
fn try_empty_parts<M: Slot<usize> + TableBuffer<u32>>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut parts = Vec::new();
    let mut i = 0;
    while i < rows.len() {
        parts = with_empty_parts(heap, parts, key_of(vs, &rows[i]), host)?;
        i += 1;
    }
    Ok(parts)
}

/// What a part of a key is for its conflicts (Lean `Conflict` asks of the parts at one place of
/// two keys that one scalar matches both): a value with a scalar of a kind, which matches its own
/// scalar only; a range whose ends are of one kind and which contains values, which matches the
/// scalars from its start up to its end; or a part that matches no scalar.
#[derive(Clone, Copy)]
enum Shape {
    Point(usize, usize),
    Span(usize, usize, usize),
    Never,
}

/// A kept span already has ordered endpoints. Reading its start or end
/// does not require another comparison of their magnitudes.
fn candidate_shape(heap: &Heap, part: usize) -> Shape {
    match &heap.cells[part] {
        Cell::Range(lo, hi) => match (sc_kind(heap, *lo), sc_kind(heap, *hi)) {
            (Some(a), Some(b)) => {
                if a == b {
                    Shape::Span(*lo, *hi, a)
                } else {
                    Shape::Never
                }
            }
            _ => Shape::Never,
        },
        _ => match sc_kind(heap, part) {
            Some(k) => Shape::Point(part, k),
            None => Shape::Never,
        },
    }
}

fn try_shape_of<M: TableBuffer<u32>>(
    heap: &Heap,
    part: usize,
    host: &mut M,
) -> Result<Shape, Stop> {
    let candidate = candidate_shape(heap, part);
    if let Shape::Span(lo, hi, _) = candidate {
        if !matches!(try_op_cmp(host, heap, lo, hi)?, Some(Order::Less)) {
            return Ok(Shape::Never);
        }
    }
    Ok(candidate)
}

/// Whether a part of a key matches some scalar.
fn matches_some<M: TableBuffer<u32>>(heap: &Heap, part: usize, host: &mut M) -> Result<bool, Stop> {
    Ok(!matches!(try_shape_of(heap, part, host)?, Shape::Never))
}

/// The kind and the start of a part that matches some scalar.
fn kind_and_start(heap: &Heap, part: usize) -> (usize, usize) {
    match candidate_shape(heap, part) {
        Shape::Point(v, k) => (k, v),
        Shape::Span(lo, _, k) => (k, lo),
        Shape::Never => panic!("BUG: a part of a kept row matches some scalar"),
    }
}

/// Whether no scalar at or after `start` matches a part that matches some scalar: a range ends
/// at or before it, and a value is before it.
fn try_ends_before<M: TableBuffer<u32>>(
    heap: &Heap,
    part: usize,
    start: usize,
    host: &mut M,
) -> Result<bool, Stop> {
    Ok(match candidate_shape(heap, part) {
        Shape::Point(v, _) => matches!(try_op_cmp(host, heap, v, start)?, Some(Order::Less)),
        Shape::Span(_, hi, _) => {
            !matches!(try_op_cmp(host, heap, hi, start)?, Some(Order::Greater))
        }
        Shape::Never => panic!("BUG: a part of a kept row matches some scalar"),
    })
}

/// The scalar at which a part that matches some scalar ends: a value is its own end, and a range
/// ends at its end.
fn end_of(heap: &Heap, part: usize) -> usize {
    match candidate_shape(heap, part) {
        Shape::Point(v, _) => v,
        Shape::Span(_, hi, _) => hi,
        Shape::Never => panic!("BUG: a part of a kept row matches some scalar"),
    }
}

/// Compare one member with the latest prior end and the next start.
/// Only a completed comparison can change the sweep's marks.
fn sweep_step<M: TableBuffer<u32>>(
    heap: &Heap,
    latest: Option<usize>,
    part: usize,
    start: usize,
    next: Option<usize>,
    host: &mut M,
) -> Result<(bool, usize), Stop> {
    let before = match latest {
        None => false,
        Some(last) => !try_ends_before(heap, last, start, host)?,
    };
    let after = match next {
        None => false,
        Some(first) => !try_ends_before(heap, part, first, host)?,
    };
    let last = match latest {
        None => part,
        Some(last) => {
            if try_ends_before(heap, last, end_of(heap, part), host)? {
                part
            } else {
                last
            }
        }
    };
    Ok((before || after, last))
}

/// Conflict detection and lookup use the same stable order of range starts.
fn range_order<M: TableBuffer<u32> + TableBuffer<usize>>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    members: &[usize],
    p: usize,
    host: &mut M,
) -> Result<(Vec<usize>, Vec<usize>), Stop> {
    let mut starts = host.fresh(members.len())?;
    let mut i = 0;
    while i < members.len() {
        starts.push(kind_and_start(heap, key_of(vs, &rows[members[i]])[p]).1);
        i += 1;
    }
    let order = try_sorted_positions(heap, false, &starts, host)?;
    Ok((starts, order))
}

/// The members of a group whose keys have their ranges at one place `p`, of one kind there: each
/// whose part at `p` overlaps the part of another member (the other parts are equal values) is
/// marked. A sweep in the order of the starts of the parts: a member overlaps a member before it
/// exactly when the latest end before it does not end before its start, and a member after it
/// exactly when it does not end before the next start. The cost is that of the sort.
fn sweep_group<M: TableBuffer<u32> + TableBuffer<usize>>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    members: &[usize],
    p: usize,
    marked: &mut [bool],
    host: &mut M,
) -> Result<(), Stop> {
    let (starts, order) = range_order(heap, rows, vs, members, p, host)?;
    let mut latest: Option<usize> = None;
    let mut k = 0;
    while k < order.len() {
        let r = members[order[k]];
        let part = key_of(vs, &rows[r])[p];
        let next = if k + 1 < order.len() {
            Some(starts[order[k + 1]])
        } else {
            None
        };
        let (overlap, last) = sweep_step(heap, latest, part, starts[order[k]], next, host)?;
        if overlap {
            marked[r] = true;
        }
        latest = Some(last);
        k += 1;
    }
    Ok(())
}

/// After pruning by the first range, check the remaining coordinates.
/// In a kept row an interval is nonempty and a point includes its own end.
fn remaining_overlap<M: TableBuffer<u32>>(
    heap: &Heap,
    a: &[usize],
    b: &[usize],
    ranges: &[usize],
    host: &mut M,
) -> Result<bool, Stop> {
    let mut overlap = true;
    let mut k = 1;
    while overlap && k < ranges.len() {
        let p = ranges[k];
        let (ka, sa) = kind_and_start(heap, a[p]);
        let (kb, sb) = kind_and_start(heap, b[p]);
        overlap = ka == kb
            && !try_ends_before(heap, a[p], sb, host)?
            && !try_ends_before(heap, b[p], sa, host)?;
        k += 1;
    }
    Ok(overlap)
}

/// Compare the row at sorted position `i` only with later candidates.
fn sweep_following<M: TableBuffer<u32>>(
    heap: &Heap,
    table: (&[Row], &[usize]),
    group: (&[usize], &[usize]),
    sorted: (&[usize], &[usize]),
    i: usize,
    marked: &mut [bool],
    host: &mut M,
) -> Result<(), Stop> {
    let (rows, vs) = table;
    let (members, ranges) = group;
    let (starts, order) = sorted;
    let r = members[order[i]];
    let a = key_of(vs, &rows[r]);
    let mut j = i + 1;
    let mut within = true;
    while within && j < order.len() {
        within = !try_ends_before(heap, a[ranges[0]], starts[order[j]], host)?;
        if within {
            let s = members[order[j]];
            if remaining_overlap(heap, a, key_of(vs, &rows[s]), ranges, host)? {
                marked[r] = true;
                marked[s] = true;
            }
        }
        j += 1;
    }
    Ok(())
}

/// In start order only the following starts within the first interval can
/// conflict. Mark in the original row array so diagnostics retain source order.
fn sweep_composite<M: TableBuffer<u32> + TableBuffer<usize>>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    members: &[usize],
    ranges: &[usize],
    marked: &mut [bool],
    host: &mut M,
) -> Result<(), Stop> {
    let p = ranges[0];
    let (starts, order) = range_order(heap, rows, vs, members, p, host)?;
    let mut i = 0;
    while i < order.len() {
        sweep_following(
            heap,
            (rows, vs),
            (members, ranges),
            (&starts, &order),
            i,
            marked,
            host,
        )?;
        i += 1;
    }
    Ok(())
}

/// An exact group conflicts whenever it has two members. Otherwise sweep
/// each scalar kind separately, sorting on the first range position.
fn try_group_marks<M: TableBuffer<u32> + TableBuffer<usize>>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    members: &[usize],
    ranges: &[usize],
    marked: &mut [bool],
    host: &mut M,
) -> Result<(), Stop> {
    if ranges.is_empty() {
        if members.len() > 1 {
            let mut i = 0;
            while i < members.len() {
                marked[members[i]] = true;
                i += 1;
            }
        }
    } else {
        let p = ranges[0];
        let mut kind = 0;
        while kind < 4 {
            let mut of_kind = host.fresh(members.len())?;
            let mut i = 0;
            while i < members.len() {
                if kind_and_start(heap, key_of(vs, &rows[members[i]])[p]).0 == kind {
                    of_kind.push(members[i]);
                }
                i += 1;
            }
            if ranges.len() == 1 {
                sweep_group(heap, rows, vs, &of_kind, p, marked, host)?;
            } else {
                sweep_composite(heap, rows, vs, &of_kind, ranges, marked, host)?;
            }
            kind += 1;
        }
    }
    Ok(())
}

/// The places of a key of length `len` that are a range that matches some scalar in some kept
/// row of that length, in order.
fn try_range_places<M: Slot<usize>>(
    marks: &KeyTable,
    len: usize,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut places = Vec::new();
    let mut k = 0;
    loop {
        if k >= len {
            return Ok(places);
        }
        if marks.get((len, k, 0)).is_some() {
            host.store(&mut places, k)?;
        }
        k += 1;
    }
}

/// Whether two kept keys of one length have equal values at every place that is no range place.
fn try_same_points<M: TableBuffer<u32>>(
    heap: &Heap,
    a: &[usize],
    b: &[usize],
    ranges: &[usize],
    host: &mut M,
) -> Result<bool, Stop> {
    let mut same = a.len() == b.len();
    let mut r = 0;
    let mut k = 0;
    while same && k < a.len() {
        if r < ranges.len() && ranges[r] == k {
            r += 1;
        } else {
            same = matches!(try_op_cmp(host, heap, a[k], b[k])?, Some(Order::Equal));
        }
        k += 1;
    }
    Ok(same)
}

/// The hash of a kept key at the places that are no range places: keys with equal values there
/// share it.
fn hash_points(heap: &Heap, key: &[usize], ranges: &[usize]) -> usize {
    let mut h = mix(2166136261, key.len());
    let mut r = 0;
    let mut k = 0;
    while k < key.len() {
        if r < ranges.len() && ranges[r] == k {
            r += 1;
        } else {
            h = mix_scalar(heap, h, key[k]);
        }
        k += 1;
    }
    h
}

fn all_match<M: TableBuffer<u32>>(heap: &Heap, key: &[usize], host: &mut M) -> Result<bool, Stop> {
    let mut k = 0;
    loop {
        if k >= key.len() {
            return Ok(true);
        }
        if !matches_some(heap, key[k], host)? {
            return Ok(false);
        }
        k += 1;
    }
}

fn mark_ranges<M: IndexBuffer>(
    heap: &Heap,
    key: &[usize],
    mut marks: KeyTable,
    host: &mut M,
) -> Result<KeyTable, Stop> {
    let mut k = 0;
    loop {
        if k >= key.len() {
            return Ok(marks);
        }
        if let Shape::Span(_, _, _) = candidate_shape(heap, key[k]) {
            host.remember(&mut marks, (key.len(), k, 0), 0)?;
        }
        k += 1;
    }
}

/// Groups linked by a collision in the index of exact key fields.
struct GroupChain<'a> {
    groups: &'a [Vec<usize>],
    next: &'a [Option<usize>],
    head: Option<usize>,
}

fn try_find_group<M: TableBuffer<u32>>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    chain: GroupChain,
    key: &[usize],
    ranges: &[usize],
    host: &mut M,
) -> Result<Option<usize>, Stop> {
    let mut at = chain.head;
    loop {
        match at {
            None => return Ok(None),
            Some(g) => {
                let first = key_of(vs, &rows[chain.groups[g][0]]);
                if try_same_points(heap, first, key, ranges, host)? {
                    return Ok(Some(g));
                }
                at = chain.next[g];
            }
        }
    }
}

/// Only a row whose fields all match some scalar contributes range positions.
fn kept_rows<M: IndexBuffer + TableBuffer<u32>>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    host: &mut M,
) -> Result<(Vec<usize>, KeyTable), Stop> {
    let mut kept = Vec::new();
    let mut marks = host.index()?;
    let mut i = 0;
    loop {
        if i >= rows.len() {
            return Ok((kept, marks));
        }
        let key = key_of(vs, &rows[i]);
        if all_match(heap, key, host)? {
            host.store(&mut kept, i)?;
            marks = mark_ranges(heap, key, marks, host)?;
        }
        i += 1;
    }
}

/// Keep group members in row order, including all hash collisions.
fn conflict_groups<M: IndexBuffer + TableBuffer<u32> + Slot<Vec<usize>> + Slot<Option<usize>>>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    kept: Vec<usize>,
    marks: &KeyTable,
    host: &mut M,
) -> Result<Vec<Vec<usize>>, Stop> {
    let mut groups: Vec<Vec<usize>> = Vec::new();
    let mut next: Vec<Option<usize>> = Vec::new();
    let mut firsts = host.index()?;
    let mut i = 0;
    loop {
        if i >= kept.len() {
            return Ok(groups);
        }
        let key = key_of(vs, &rows[kept[i]]);
        let ranges = try_range_places(marks, key.len(), host)?;
        let h = hash_points(heap, key, &ranges);
        let head = firsts.get((h, key.len(), 0));
        let chain = GroupChain {
            groups: &groups,
            next: &next,
            head,
        };
        let found = try_find_group(heap, rows, vs, chain, key, &ranges, host)?;
        match found {
            Some(g) => host.store(&mut groups[g], kept[i])?,
            None => {
                let g = groups.len();
                let mut members = Vec::new();
                host.store(&mut members, kept[i])?;
                host.store(&mut groups, members)?;
                match head {
                    None => {
                        host.store(&mut next, None)?;
                        host.remember(&mut firsts, (h, key.len(), 0), g)?;
                    }
                    Some(first) => {
                        let successor = next[first];
                        host.store(&mut next, successor)?;
                        next[first] = Some(g);
                    }
                }
            }
        }
        i += 1;
    }
}

fn mark_groups<M: IndexBuffer + TableBuffer<u32> + TableBuffer<usize> + TableBuffer<bool>>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    marks: &KeyTable,
    groups: Vec<Vec<usize>>,
    host: &mut M,
) -> Result<Vec<bool>, Stop> {
    let mut marked: Vec<bool> = host.fresh(rows.len())?;
    let mut i = 0;
    while i < rows.len() {
        marked.push(false);
        i += 1;
    }
    let mut g = 0;
    loop {
        if g >= groups.len() {
            return Ok(marked);
        }
        let len = key_of(vs, &rows[groups[g][0]]).len();
        let ranges = try_range_places(marks, len, host)?;
        try_group_marks(heap, rows, vs, &groups[g], &ranges, &mut marked, host)?;
        g += 1;
    }
}

/// The indexes of the rows whose key conflicts with the key of another row, in the order of the
/// rows: Lean `conflictKeys`. A row with a part that matches no scalar conflicts with none. The
/// kept rows go into groups of one key length and equal values at the places that are a range in
/// no kept row of that length (found through a table on the hash of those values), since keys
/// conflict only within a group. The rows of each group that conflict are marked by
/// `mark_groups`, and the marked rows are then listed in order.
fn try_conflict_rows<
    M: IndexBuffer
        + TableBuffer<u32>
        + TableBuffer<usize>
        + TableBuffer<bool>
        + Slot<Vec<usize>>
        + Slot<Option<usize>>,
>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let (kept, marks) = kept_rows(heap, rows, vs, host)?;
    let groups = conflict_groups(heap, rows, vs, kept, &marks, host)?;
    let marked = mark_groups(heap, rows, vs, &marks, groups, host)?;
    let mut conflicting = Vec::new();
    let mut i = 0;
    loop {
        if i >= marked.len() {
            return Ok(conflicting);
        }
        if marked[i] {
            host.store(&mut conflicting, i)?;
        }
        i += 1;
    }
}

/// The empty fields precede the conflicting keys, each in input order.
struct KeyIssues<'a> {
    rows: &'a [Row],
    values: &'a [usize],
    empty: &'a [usize],
    conflicting: &'a [usize],
}

pub(super) trait IssueBuffer {
    fn owner(&mut self, heap: &mut Heap, ctx: Ctx, frame: usize) -> Result<usize, Stop>;
    fn empty_key(&mut self, heap: &mut Heap, owner: usize, value: usize) -> Result<usize, Stop>;
    fn duplicate_key(
        &mut self,
        heap: &mut Heap,
        owner: usize,
        key: &[usize],
    ) -> Result<usize, Stop>;
    fn violation(&mut self, heap: &mut Heap, causes: &[usize]) -> Result<usize, Stop>;
}

impl IssueBuffer for Direct {
    fn owner(&mut self, heap: &mut Heap, ctx: Ctx, frame: usize) -> Result<usize, Stop> {
        Ok(subject(ctx, heap, frame))
    }

    fn empty_key(&mut self, heap: &mut Heap, owner: usize, value: usize) -> Result<usize, Stop> {
        Ok(heap.intern(Draft::Source(owner, ReqDraft::KeyContainsValue(value))))
    }

    fn duplicate_key(
        &mut self,
        heap: &mut Heap,
        owner: usize,
        key: &[usize],
    ) -> Result<usize, Stop> {
        Ok(heap.intern(Draft::Source(owner, ReqDraft::KeysDistinct(key))))
    }

    fn violation(&mut self, heap: &mut Heap, causes: &[usize]) -> Result<usize, Stop> {
        Ok(heap.intern(Draft::Violation(causes)))
    }
}

impl<M: Storage> IssueBuffer for M {
    fn owner(&mut self, heap: &mut Heap, ctx: Ctx, frame: usize) -> Result<usize, Stop> {
        try_subject(ctx, heap, frame, self)
    }

    fn empty_key(&mut self, heap: &mut Heap, owner: usize, value: usize) -> Result<usize, Stop> {
        heap.try_empty_key(owner, value, self)
    }

    fn duplicate_key(
        &mut self,
        heap: &mut Heap,
        owner: usize,
        key: &[usize],
    ) -> Result<usize, Stop> {
        heap.try_duplicate_key(owner, key, self)
    }

    fn violation(&mut self, heap: &mut Heap, causes: &[usize]) -> Result<usize, Stop> {
        heap.try_violation(causes, self)
    }
}

/// Each diagnostic uses the same subject. Borrow the original key until
/// the heap needs its contents, then retain only the first source ID.
fn try_key_issues<M: IndexBuffer + IssueBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    issues: KeyIssues,
    host: &mut M,
) -> Result<Outcome, Stop> {
    let owner = host.owner(heap, ctx, frame)?;
    let mut seen = host.index()?;
    let mut causes = Vec::new();
    let count = issues.empty.len() + issues.conflicting.len();
    let mut i = 0;
    loop {
        if i >= count {
            let id = host.violation(heap, &causes)?;
            return Ok(Outcome::Violation(id));
        }
        let source = if i < issues.empty.len() {
            host.empty_key(heap, owner, issues.empty[i])?
        } else {
            let row = issues.conflicting[i - issues.empty.len()];
            let key = key_of(issues.values, &issues.rows[row]);
            host.duplicate_key(heap, owner, key)?
        };
        merge_sources(&mut causes, &mut seen, &[source], host)?;
        i += 1;
    }
}

pub(super) trait TableWriter {
    fn table(&mut self, heap: &mut Heap, rows: &[Row], values: &[usize]) -> Result<usize, Stop>;
}

impl TableWriter for Direct {
    fn table(&mut self, heap: &mut Heap, rows: &[Row], values: &[usize]) -> Result<usize, Stop> {
        Ok(intern_table(heap, rows, values))
    }
}

impl<M: Storage> TableWriter for M {
    fn table(&mut self, heap: &mut Heap, rows: &[Row], values: &[usize]) -> Result<usize, Stop> {
        heap.try_table(rows, values, self)
    }
}

/// `unique` and `index`: Lean `keyedOut`.
pub fn keyed_out(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    index: bool,
    vs: &[usize],
) -> Option<Outcome> {
    crate::plan::types::copied(try_keyed_out(ctx, heap, frame, index, vs, &mut Direct))
}

pub(super) fn try_keyed_out<
    M: IndexBuffer
        + TableBuffer<u32>
        + TableBuffer<usize>
        + TableBuffer<bool>
        + Slot<usize>
        + Slot<Vec<usize>>
        + Slot<Option<usize>>
        + IssueBuffer
        + OperandBuffer
        + TableWriter
        + Slot<Row>,
>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    index: bool,
    vs: &[usize],
    host: &mut M,
) -> Result<Option<Outcome>, Stop> {
    match try_parse_rows(ctx, heap, vs, host)? {
        None => Ok(None),
        Some(rows) => Ok(Some(try_keyed_rows(
            ctx, heap, frame, index, rows, vs, host,
        )?)),
    }
}

/// The outcome for the rows of `unique` and `index`.
fn try_keyed_rows<
    M: IndexBuffer
        + TableBuffer<u32>
        + TableBuffer<usize>
        + TableBuffer<bool>
        + Slot<usize>
        + Slot<Vec<usize>>
        + Slot<Option<usize>>
        + IssueBuffer
        + OperandBuffer
        + TableWriter,
>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    index: bool,
    rows: Vec<Row>,
    vs: &[usize],
    host: &mut M,
) -> Result<Outcome, Stop> {
    let empties = try_empty_parts(heap, &rows, vs, host)?;
    let conflicting = try_conflict_rows(heap, &rows, vs, host)?;
    let distinct = conflicting.is_empty();
    if !empties.is_empty() || (index && !distinct) {
        let issues = KeyIssues {
            rows: &rows,
            values: vs,
            empty: &empties,
            conflicting: if index { &conflicting } else { &[] },
        };
        try_key_issues(ctx, heap, frame, issues, host)
    } else if index {
        Ok(Outcome::Val(host.table(heap, &rows, vs)?))
    } else {
        Ok(Outcome::Val(host.boolean(heap, distinct)?))
    }
}

/// A lookup key must have a scalar at each position. Keep the IDs so text,
/// measures and large numbers stay in the heap during the search.
fn scalar_keys(heap: &Heap, keys: &[usize]) -> bool {
    let mut i = 0;
    while i < keys.len() {
        if sc_kind(heap, keys[i]).is_none() {
            return false;
        }
        i += 1;
    }
    true
}

pub(super) fn matches_value<M: TableBuffer<u32>>(
    heap: &Heap,
    part: usize,
    value: usize,
    host: &mut M,
) -> Result<bool, Stop> {
    if matches!(&heap.cells[part], Cell::Range(_, _)) {
        Ok(matches!(
            crate::eval::lists::try_membership(host, heap, &[value, part])?,
            Some(true)
        ))
    } else {
        Ok(matches!(
            try_op_cmp(host, heap, part, value)?,
            Some(Order::Equal)
        ))
    }
}

/// A range contains its lower endpoint and excludes its upper endpoint.
fn key_matches<M: TableBuffer<u32>>(
    heap: &Heap,
    key: &[usize],
    keys: &[usize],
    host: &mut M,
) -> Result<bool, Stop> {
    let mut ok = key.len() == keys.len();
    let mut i = 0;
    while ok && i < key.len() {
        ok = matches_value(heap, key[i], keys[i], host)?;
        i += 1;
    }
    Ok(ok)
}

/// The index of a table with keys for `lookup`, made with the table. A row whose key has a part
/// that matches no scalar matches nothing and is in no group. A row whose key has no range is in
/// a group of the hash of its values (with the place 0 and the kind 0); one whose key has one
/// range, at the place `p`, in a group of the hash of the values at its other places, `p + 1` and
/// the kind of the range. Composite groups use the first range for ordering and store
/// their range positions once per distinct shape in `multiple`. Collisions chain via `next`.
pub struct KeyedIndex {
    pub firsts: KeyTable,
    pub groups: Vec<Vec<usize>>,
    pub next: Vec<Option<usize>>,
    pub places: Vec<(usize, usize)>,
    pub multiple: Vec<Vec<usize>>,
}

/// The group of a row in an index: the first group of the chain of its key whose first row has the
/// same values at the places that are no range, made when there is none.
fn group_of<M: IndexBuffer + TableBuffer<u32> + Slot<Vec<usize>> + Slot<Option<usize>>>(
    heap: &Heap,
    mut index: KeyedIndex,
    rows: &[Row],
    vs: &[usize],
    key: (usize, usize, usize),
    probe: (&[usize], &[usize]),
    host: &mut M,
) -> Result<(usize, KeyedIndex), Stop> {
    let head = index.firsts.get(key);
    let chain = GroupChain {
        groups: &index.groups,
        next: &index.next,
        head,
    };
    let found = try_find_group(heap, rows, vs, chain, probe.0, probe.1, host)?;
    match found {
        Some(g) => Ok((g, index)),
        None => {
            let g = index.groups.len();
            host.store(&mut index.groups, Vec::new())?;
            match head {
                None => {
                    host.store(&mut index.next, None)?;
                    host.remember(&mut index.firsts, key, g)?;
                }
                Some(first) => {
                    let successor = index.next[first];
                    host.store(&mut index.next, successor)?;
                    index.next[first] = Some(g);
                }
            }
            Ok((g, index))
        }
    }
}

/// The cell of a table with keys, interned with its index: a new cell gets its index for
/// `lookup`, as `lookup_of` requires of every table with keys.
pub fn intern_table(heap: &mut Heap, rows: &[Row], vs: &[usize]) -> usize {
    let made = heap.cells.len();
    let table = heap.intern(Draft::Keyed(rows, vs));
    if table == made {
        let lookup = keyed_index(heap, rows, vs);
        heap.lookups.push(lookup);
        if !heap.lookup_of.insert((table, 0, 0), heap.lookups.len() - 1) {
            panic!("BUG: a new table cell has no index yet");
        }
    }
    table
}

/// Only groups with a range need ordering. The member IDs stay in
/// their original order until the entire replacement is available.
fn sort_groups<M: TableBuffer<u32> + TableBuffer<usize>>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    mut groups: Vec<Vec<usize>>,
    spans: Vec<Option<usize>>,
    host: &mut M,
) -> Result<Vec<Vec<usize>>, Stop> {
    let mut g = 0;
    loop {
        if g >= groups.len() {
            return Ok(groups);
        }
        if let Some(p) = spans[g] {
            let members = &groups[g];
            let (_, order) = range_order(heap, rows, vs, members, p, host)?;
            let mut sorted = host.fresh(order.len())?;
            let mut m = 0;
            while m < order.len() {
                sorted.push(members[order[m]]);
                m += 1;
            }
            groups[g] = sorted;
        }
        g += 1;
    }
}

/// A key with an empty part cannot match a lookup. Keep only the
/// positions of the ranges for the exact-field hash.
fn index_shapes<M: Slot<usize> + TableBuffer<u32>>(
    heap: &Heap,
    key: &[usize],
    host: &mut M,
) -> Result<(bool, Vec<usize>), Stop> {
    let mut ranges = Vec::new();
    let mut k = 0;
    loop {
        if k >= key.len() {
            return Ok((true, ranges));
        }
        match try_shape_of(heap, key[k], host)? {
            Shape::Never => return Ok((false, ranges)),
            Shape::Span(_, _, _) => host.store(&mut ranges, k)?,
            Shape::Point(_, _) => {}
        }
        k += 1;
    }
}

/// Exact keys have tag zero. A range uses its one-based position and
/// scalar kind. Kinds 0 through 3 identify single ranges. For multiple
/// ranges the second field is the one-based index of the shape instead.
fn group_tag(
    heap: &Heap,
    key: &[usize],
    ranges: &[usize],
    shapes: &[Vec<usize>],
) -> ((usize, usize, usize), Option<usize>) {
    let h = hash_points(heap, key, ranges);
    if ranges.is_empty() {
        ((h, 0, 0), None)
    } else if ranges.len() == 1 {
        let p = ranges[0];
        let kind = kind_and_start(heap, key[p]).0;
        ((h, p + 1, kind), Some(p))
    } else {
        let p = ranges[0];
        let kind = kind_and_start(heap, key[p]).0;
        let mut i = 0;
        while i < shapes.len() && !crate::ir::syntax::same_ids(&shapes[i], ranges) {
            i += 1;
        }
        ((h, i + 1, kind + 4), Some(p))
    }
}

/// The index of the rows of a table for `lookup`.
pub fn keyed_index(heap: &Heap, rows: &[Row], vs: &[usize]) -> KeyedIndex {
    crate::plan::types::copied(try_keyed_index(heap, rows, vs, &mut Direct))
}

pub(super) fn try_keyed_index<
    M: IndexBuffer
        + TableBuffer<u32>
        + TableBuffer<usize>
        + Slot<Vec<usize>>
        + Slot<Option<usize>>
        + Slot<(usize, usize)>,
>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    host: &mut M,
) -> Result<KeyedIndex, Stop> {
    Ok(build_keyed_index(heap, rows, vs, host)?.0)
}

/// The position table deduplicates registrations while building the index.
/// Lookup only needs the ordered positions and can release that table.
fn build_keyed_index<
    M: IndexBuffer
        + TableBuffer<u32>
        + TableBuffer<usize>
        + Slot<Vec<usize>>
        + Slot<Option<usize>>
        + Slot<(usize, usize)>,
>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    host: &mut M,
) -> Result<(KeyedIndex, KeyTable), Stop> {
    let mut index = KeyedIndex {
        firsts: host.index()?,
        groups: Vec::new(),
        next: Vec::new(),
        places: Vec::new(),
        multiple: Vec::new(),
    };
    let mut place_index = host.index()?;
    let mut spans = Vec::new();
    let mut i = 0;
    loop {
        if i >= rows.len() {
            index.groups = sort_groups(heap, rows, vs, index.groups, spans, host)?;
            return Ok((index, place_index));
        }
        let key = key_of(vs, &rows[i]);
        let (ok, ranges) = index_shapes(heap, key, host)?;
        if ok {
            let (tag, span) = group_tag(heap, key, &ranges, &index.multiple);
            let (g, updated) = group_of(heap, index, rows, vs, tag, (key, &ranges), host)?;
            index = updated;
            host.store(&mut index.groups[g], i)?;
            if g == spans.len() {
                host.store(&mut spans, span)?;
            }
            if ranges.len() > 1 {
                if tag.1 > index.multiple.len() {
                    host.store(&mut index.multiple, ranges)?;
                }
            } else if let Some(p) = span {
                if host.remember(&mut place_index, (key.len(), p, 0), 0)? {
                    host.store(&mut index.places, (key.len(), p))?;
                }
            }
        }
        i += 1;
    }
}

/// The first row of a group whose key matches the scalars: the group's first row when its key has
/// no range.
fn match_in_group<M: TableBuffer<u32>>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    members: &[usize],
    keys: &[usize],
    host: &mut M,
) -> Result<Option<usize>, Stop> {
    if !members.is_empty() && key_matches(heap, key_of(vs, &rows[members[0]]), keys, host)? {
        Ok(Some(members[0]))
    } else {
        Ok(None)
    }
}

/// Binary search for the first start strictly after the probe.
fn span_upper_bound<M: TableBuffer<u32>>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    members: &[usize],
    keys: &[usize],
    p: usize,
    host: &mut M,
) -> Result<usize, Stop> {
    let mut lo = 0;
    let mut hi = members.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let start = kind_and_start(heap, key_of(vs, &rows[members[mid]])[p]).1;
        if matches!(
            try_op_cmp(host, heap, start, keys[p])?,
            Some(Order::Greater)
        ) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Ok(lo)
}

/// For a single range, distinctness leaves at most the preceding interval.
/// For multiple ranges, earlier intervals may still match the whole key.
fn match_in_spans<M: TableBuffer<u32>>(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    members: &[usize],
    keys: &[usize],
    span: (usize, bool),
    host: &mut M,
) -> Result<Option<usize>, Stop> {
    let (p, multiple) = span;
    let lo = span_upper_bound(heap, rows, vs, members, keys, p, host)?;
    let mut found = None;
    let mut remaining = lo;
    while found.is_none() && remaining > 0 && (multiple || remaining == lo) {
        remaining -= 1;
        let r = members[remaining];
        if key_matches(heap, key_of(vs, &rows[r]), keys, host)? {
            found = Some(r);
        }
    }
    Ok(found)
}

/// The groups of the chain of a key of the index: the first match in them.
fn match_in_chain<M: TableBuffer<u32>>(
    heap: &Heap,
    index: &KeyedIndex,
    rows: &[Row],
    vs: &[usize],
    key: (usize, usize, usize),
    keys: &[usize],
    host: &mut M,
) -> Result<Option<usize>, Stop> {
    let mut at = index.firsts.get(key);
    let mut found = None;
    while found.is_none() && at.is_some() {
        let g = at.expect("BUG: a group of the chain is being looked at");
        found = if key.1 == 0 {
            match_in_group(heap, rows, vs, &index.groups[g], keys, host)?
        } else {
            let multiple = key.2 >= 4;
            let p = if multiple {
                index.multiple[key.1 - 1][0]
            } else {
                key.1 - 1
            };
            match_in_spans(heap, rows, vs, &index.groups[g], keys, (p, multiple), host)?
        };
        at = index.next[g];
    }
    Ok(found)
}

/// Probe each distinct composite shape once. Equal lower bounds
/// are resolved by checking every component in declaration order.
fn find_multiple<M: TableBuffer<u32>>(
    heap: &Heap,
    index: &KeyedIndex,
    rows: &[Row],
    vs: &[usize],
    keys: &[usize],
    host: &mut M,
) -> Result<Option<usize>, Stop> {
    let mut found = None;
    let mut j = 0;
    while found.is_none() && j < index.multiple.len() {
        let ranges = &index.multiple[j];
        if ranges[ranges.len() - 1] < keys.len() {
            if let Some(kind) = sc_kind(heap, keys[ranges[0]]) {
                let h = hash_points(heap, keys, ranges);
                found = match_in_chain(heap, index, rows, vs, (h, j + 1, kind + 4), keys, host)?;
            }
        }
        j += 1;
    }
    Ok(found)
}

/// Fast path for exact keys and a single interval at any position.
fn find_simple<M: TableBuffer<u32>>(
    heap: &Heap,
    index: &KeyedIndex,
    rows: &[Row],
    vs: &[usize],
    keys: &[usize],
    host: &mut M,
) -> Result<Option<usize>, Stop> {
    let mut found = match_in_chain(
        heap,
        index,
        rows,
        vs,
        (hash_points(heap, keys, &[]), 0, 0),
        keys,
        host,
    )?;
    let mut i = 0;
    while found.is_none() && i < index.places.len() {
        let (len, p) = index.places[i];
        if len == keys.len() {
            if let Some(kind) = sc_kind(heap, keys[p]) {
                let h = hash_points(heap, keys, &[p]);
                found = match_in_chain(heap, index, rows, vs, (h, p + 1, kind), keys, host)?;
            }
        }
        i += 1;
    }
    Ok(found)
}

/// The row whose key matches the scalars of the values, through the index: the keys of the
/// rows of a table that `index` made conflict with none other (Lean `Distinct`), so at most one
/// row matches, and the index finds it when there is one.
fn find_row<M: TableBuffer<u32>>(
    heap: &Heap,
    index: &KeyedIndex,
    rows: &[Row],
    vs: &[usize],
    keys: &[usize],
    host: &mut M,
) -> Result<Option<usize>, Stop> {
    let mut found = find_simple(heap, index, rows, vs, keys, host)?;
    if found.is_none() {
        found = find_multiple(heap, index, rows, vs, keys, host)?;
    }
    Ok(found)
}

enum Probe {
    Undefined,
    Miss,
    Instance(usize),
}

/// Only a successful search selects a row. A miss retains the keys in their
/// original order for the requirement, and a refusal leaves the heap intact.
fn probe<M: TableBuffer<u32>>(heap: &Heap, vs: &[usize], host: &mut M) -> Result<Probe, Stop> {
    if vs.is_empty() {
        return Ok(Probe::Undefined);
    }
    let (r, v) = match &heap.cells[vs[0]] {
        Cell::Keyed(r, v) => (*r, *v),
        _ => return Ok(Probe::Undefined),
    };
    let keys = &vs[1..vs.len()];
    if !scalar_keys(heap, keys) {
        return Ok(Probe::Undefined);
    }
    let at = match heap.lookup_of.get((vs[0], 0, 0)) {
        Some(at) => at,
        None => panic!("BUG: a table with keys has its index"),
    };
    match find_row(
        heap,
        &heap.lookups[at],
        heap.rows_of(r),
        heap.ids_of(v),
        keys,
        host,
    )? {
        Some(row) => Ok(Probe::Instance(heap.rows_of(r)[row].instance)),
        None => Ok(Probe::Miss),
    }
}

pub fn lookup_out(ctx: Ctx, heap: &mut Heap, frame: usize, vs: &[usize]) -> Option<Outcome> {
    match probe(heap, vs, &mut Direct) {
        Ok(Probe::Undefined) => None,
        Ok(Probe::Instance(instance)) => Some(Outcome::Val(value_inst(heap, instance))),
        Ok(Probe::Miss) => Some(raise(
            ctx,
            heap,
            frame,
            Requirement::Match(copy_ids(&vs[1..vs.len()])),
        )),
        Err(_) => panic!("BUG: direct lookup requires representable comparisons"),
    }
}

pub(super) fn try_lookup_out<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    vs: &[usize],
    host: &mut M,
) -> Result<Outcome, Stop> {
    match probe(heap, vs, host)? {
        Probe::Undefined => panic!("BUG: a lookup in a table by keys"),
        Probe::Instance(instance) => Ok(Outcome::Val(heap.try_inst(instance, host)?)),
        Probe::Miss => {
            crate::eval::outcomes::try_raise_match(ctx, heap, frame, &vs[1..vs.len()], host)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{find_row, key_of, keyed_index, scalar_keys};
    use crate::eval::heap::{number_draft, Draft, Heap, MeasDraft, Row};
    use crate::eval::orders::{conflict, part_matches, sc_of};
    use crate::math::{naturals, rationals};
    use crate::plan::occurrences::Direct;

    fn conflict_rows(heap: &Heap, rows: &[Row], vs: &[usize]) -> Vec<usize> {
        super::try_conflict_rows(heap, rows, vs, &mut Direct).expect("direct row scan")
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

    /// A scalar value: mostly numbers (some as amounts, some halves), sometimes a ratio or a text.
    fn scalar(heap: &mut Heap, s: &mut Seeds) -> usize {
        let n = s.next(7) as i64;
        match s.next(12) {
            0 => heap.intern(Draft::Amount(
                number_draft(&rationals::from_i64(n)),
                MeasDraft::Ratio,
            )),
            1 => heap.intern(Draft::Text(&[n as u32])),
            2 => heap.intern(Draft::Amount(
                number_draft(&rationals::from_i64(n)),
                MeasDraft::Dimension(&[(1, 1)]),
            )),
            3 => number(heap, 2 * n + 1, 2),
            _ => number(heap, n, 1),
        }
    }

    /// A part of a key: a scalar, a range, or (rarely) a value with no scalar.
    fn part(heap: &mut Heap, s: &mut Seeds, range: bool) -> usize {
        if range {
            let lo = scalar(heap, s);
            let hi = scalar(heap, s);
            heap.intern(Draft::Range(lo, hi))
        } else if s.next(40) == 0 {
            heap.intern(Draft::List(&[]))
        } else {
            scalar(heap, s)
        }
    }

    /// Mix exact, trailing, leading and multidimensional ranges with different arities.
    fn rows(heap: &mut Heap, s: &mut Seeds, n: usize) -> (Vec<Row>, Vec<usize>) {
        let mut rows = Vec::new();
        let mut vs = Vec::new();
        let shape = s.next(6);
        let mut i = 0;
        while i < n {
            let len = if s.next(10) == 0 {
                3
            } else {
                1 + (shape as usize % 2)
            };
            let start = vs.len();
            let mut k = 0;
            while k < len {
                let range = match shape {
                    0 => false,
                    1 | 2 => k + 1 == len,
                    3 => k + 1 == len && s.next(2) == 0,
                    4 => k == 0,
                    _ => s.next(2) == 0,
                };
                vs.push(part(heap, s, range));
                k += 1;
            }
            rows.push(Row {
                instance: 7000 + i,
                key_start: start,
                key_len: len,
            });
            i += 1;
        }
        (rows, vs)
    }

    /// The rows whose key conflicts with the key of another row, by a search of every row with
    /// every other row.
    fn rows_by_search(heap: &Heap, rows: &[Row], vs: &[usize]) -> Vec<usize> {
        let mut found = Vec::new();
        let mut i = 0;
        while i < rows.len() {
            let mut conflicts = false;
            let mut j = 0;
            while j < rows.len() {
                if j != i && conflict(heap, key_of(vs, &rows[i]), key_of(vs, &rows[j])) {
                    conflicts = true;
                }
                j += 1;
            }
            if conflicts {
                found.push(i);
            }
            i += 1;
        }
        found
    }

    #[test]
    fn the_conflicting_rows_are_those_of_the_search_in_their_order() {
        let mut heap = Heap::new();
        let mut s = Seeds(88172645463325252);
        let mut trial = 0;
        let mut found = 0;
        while trial < 3000 {
            let n = s.next(30) as usize;
            let (rows, vs) = rows(&mut heap, &mut s, n);
            let expected = rows_by_search(&heap, &rows, &vs);
            assert_eq!(conflict_rows(&heap, &rows, &vs), expected);
            found += expected.len();
            trial += 1;
        }
        assert!(found > 1000);
    }

    /// Rows whose keys are one part each.
    fn single_part_rows(parts: &[usize]) -> (Vec<Row>, Vec<usize>) {
        let mut rows = Vec::new();
        let mut i = 0;
        while i < parts.len() {
            rows.push(Row {
                instance: 7000 + i,
                key_start: i,
                key_len: 1,
            });
            i += 1;
        }
        (rows, parts.to_vec())
    }

    #[test]
    fn key_diagnostics_keep_first_causes_through_every_refused_growth() {
        use crate::eval::context::Ctx;
        use crate::eval::heap::{Cell, Req};
        use crate::eval::outcome::Outcome;
        use crate::eval::request::Request;
        use crate::eval::storage::Reservations;

        let program = crate::eval::tests::given_program(None);
        let request = Request::new();
        let ctx = Ctx::new(&program, &request);
        Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let frame = ctx.root_places(&mut heap)[0].frame;
            let ids: Vec<_> = (0..20)
                .map(|i| heap.intern(Draft::Num(number_draft(&rationals::from_i64(i)))))
                .collect();
            let empty = heap.intern(Draft::Range(ids[1], ids[1]));
            let parts = ids.repeat(2);
            let (rows, values) = single_part_rows(&parts);
            let conflicts: Vec<_> = (0..rows.len()).collect();
            let issues = super::KeyIssues {
                rows: &rows,
                values: &values,
                empty: &[empty, empty],
                conflicting: &conflicts,
            };
            let Outcome::Violation(id) =
                super::try_key_issues(ctx, &mut heap, frame, issues, host)?
            else {
                panic!("BUG: key diagnostics must produce a violation");
            };
            let causes = heap.sources_of(id);
            assert_eq!(causes.len(), 1 + ids.len());
            let Cell::Source(owner, Req::KeyContainsValue(field)) = heap.cells[causes[0]] else {
                panic!("BUG: the empty range must be reported first");
            };
            assert_eq!(field, empty);
            for (cause, expected) in causes[1..].iter().zip(ids) {
                let Cell::Source(subject, Req::KeysDistinct(key)) = heap.cells[*cause] else {
                    panic!("BUG: each conflicting key must be reported once");
                };
                assert_eq!(subject, owner);
                assert_eq!(heap.ids_of(key), [expected]);
            }
            Ok(())
        });
    }

    #[test]
    fn keyed_table_publishes_all_buffers_together_and_reuses_the_id() {
        use crate::eval::storage::Reservations;

        for existing in [0, 8] {
            Reservations::check_prefixes(|host| {
                let mut heap = Heap::new();
                let instance = heap.intern(Draft::Instance(0, 0, &[]));
                let rows = [Row {
                    instance,
                    key_start: 0,
                    key_len: 1,
                }];
                let mut saved = Vec::new();
                for n in 1..=existing {
                    let field = number(&mut heap, n, 1);
                    saved.push(super::intern_table(&mut heap, &rows, &[field]));
                }
                let field = number(&mut heap, 17, 1);
                let mut n = 18;
                while heap.cells.len() < heap.index.slots.len() / 2 {
                    number(&mut heap, n, 1);
                    n += 1;
                }
                let made = heap.cells.len();
                let slots = heap.index.slots.clone();
                let registry = heap.lookup_of.slots.clone();
                let ids = heap.ids.clone();
                let lengths = heap.rows.iter().map(Vec::len).collect::<Vec<_>>();
                let result = heap.try_table(&rows, &[field], host);
                for (i, id) in saved.iter().enumerate() {
                    assert_eq!(heap.lookup_of.get((*id, 0, 0)), Some(i));
                    assert_eq!(heap.lookups[i].groups, [vec![0]]);
                }
                if result.is_err() {
                    assert_eq!(heap.cells.len(), made);
                    assert_eq!(heap.index.slots, slots);
                    assert_eq!(heap.ids, ids);
                    assert_eq!(heap.rows.iter().map(Vec::len).collect::<Vec<_>>(), lengths);
                    assert_eq!(heap.lookups.len(), saved.len());
                    assert_eq!(heap.lookup_of.slots, registry);
                    assert_eq!(heap.lookup_of.entries.len(), saved.len());
                    assert_eq!(heap.find(Draft::Keyed(&rows, &[field])), None);
                }
                let id = result?;
                assert_eq!(id, made);
                assert_eq!(heap.lookup_of.get((id, 0, 0)), Some(saved.len()));
                assert_eq!(heap.lookups[saved.len()].groups, [vec![0]]);
                assert_eq!(heap.index.slots.len(), slots.len() * 2);
                if existing == 8 {
                    assert_eq!(heap.lookup_of.slots.len(), registry.len() * 2);
                }
                let requests = host.sizes.len();
                assert_eq!(heap.try_table(&rows, &[field], host).unwrap(), id);
                assert_eq!(host.sizes.len(), requests);
                Ok(())
            });
        }
    }

    #[test]
    fn range_groups_preserve_stable_order_across_every_refusal() {
        use crate::eval::storage::Reservations;

        let mut heap = Heap::new();
        let lower = number(&mut heap, 2, 1);
        let middle = number(&mut heap, 3, 1);
        let upper = number(&mut heap, 7, 1);
        let late = heap.intern(Draft::Range(middle, upper));
        let early = heap.intern(Draft::Range(lower, middle));
        let (rows, values) = single_part_rows(&[late, early, middle, late, early, late, early]);
        let groups = Reservations::check_prefixes(|host| {
            super::sort_groups(
                &heap,
                &rows,
                &values,
                vec![vec![3, 4, 0, 1], vec![2], vec![5, 6]],
                vec![Some(0), None, Some(0)],
                host,
            )
        });
        assert_eq!(groups, [vec![4, 1, 3, 0], vec![2], vec![6, 5]]);
    }

    #[test]
    fn more_ranges_than_rows_survive_every_refusal() {
        use crate::eval::storage::Reservations;

        let mut heap = Heap::new();
        let lower = number(&mut heap, 2, 1);
        let middle = number(&mut heap, 3, 1);
        let upper = number(&mut heap, 7, 1);
        let early = heap.intern(Draft::Range(lower, middle));
        let late = heap.intern(Draft::Range(middle, upper));
        let span = heap.intern(Draft::Range(lower, upper));
        let rows = [
            Row {
                instance: 7000,
                key_start: 0,
                key_len: 3,
            },
            Row {
                instance: 7001,
                key_start: 3,
                key_len: 3,
            },
        ];
        let mut values = [span, span, early, span, span, late];
        let distinct = Reservations::check_prefixes(|host| {
            super::try_conflict_rows(&heap, &rows, &values, host)
        });
        assert!(distinct.is_empty());
        let index = Reservations::check_prefixes(|host| {
            super::try_keyed_index(&heap, &rows, &values, host)
        });
        assert_eq!(index.multiple, [vec![0, 1, 2]]);
        for (height, expected) in [(lower, Some(0)), (middle, Some(1)), (upper, None)] {
            let found = Reservations::check_prefixes(|host| {
                find_row(
                    &heap,
                    &index,
                    &rows,
                    &values,
                    &[middle, lower, height],
                    host,
                )
            });
            assert_eq!(found, expected);
        }
        values[5] = span;
        let conflicting = Reservations::check_prefixes(|host| {
            super::try_conflict_rows(&heap, &rows, &values, host)
        });
        assert_eq!(conflicting, [0, 1]);
    }

    #[test]
    fn range_marks_survive_index_growth_and_repeated_key_lengths() {
        use crate::eval::storage::Reservations;

        let mut heap = Heap::new();
        let lower = number(&mut heap, 2, 1);
        let upper = number(&mut heap, 7, 1);
        let span = heap.intern(Draft::Range(lower, upper));
        let mut rows = Vec::new();
        let mut fields = Vec::new();
        for width in (1..=24).chain(1..=24) {
            rows.push(Row {
                instance: 7000 + rows.len(),
                key_start: fields.len(),
                key_len: width,
            });
            fields.resize(fields.len() + width - 1, lower);
            fields.push(span);
        }
        let (kept, marks) =
            Reservations::check_prefixes(|host| super::kept_rows(&heap, &rows, &fields, host));
        assert_eq!(kept, (0..48).collect::<Vec<_>>());
        assert_eq!(marks.entries.len(), 24);
        let matches = Reservations::check_prefixes(|host| {
            super::try_conflict_rows(&heap, &rows, &fields, host)
        });
        assert_eq!(matches, kept);
        assert!(marks.slots.len() > 16);
        let (index, place_index) = Reservations::check_prefixes(|host| {
            super::build_keyed_index(&heap, &rows, &fields, host)
        });
        assert_eq!(
            index.places,
            (1..=24).map(|w| (w, w - 1)).collect::<Vec<_>>()
        );
        assert_eq!(
            index.groups,
            (0..24).map(|i| vec![i, i + 24]).collect::<Vec<_>>()
        );
        assert_eq!(index.next.len(), 24);
        assert!(place_index.slots.len() > 16);
        assert!(index.firsts.slots.len() > 16);
        for width in 1..=24 {
            assert_eq!(marks.get((width, width - 1, 0)), Some(0));
            assert_eq!(place_index.get((width, width - 1, 0)), Some(0));
            let places =
                Reservations::check_prefixes(|host| super::try_range_places(&marks, width, host));
            assert_eq!(places, [width - 1]);
        }
    }

    #[test]
    fn large_key_comparisons_stop_at_each_refusal_and_keep_half_open_bounds() {
        use super::{try_empty_parts, try_ends_before, try_same_points, try_shape_of, Shape};
        use crate::eval::storage::Reservations;
        use crate::math::naturals::Natural;

        let mut heap = Heap::new();
        let mut magnitude = |low| {
            let value = rationals::whole(
                false,
                Natural {
                    limbs: vec![low, 0, 0, 0, 1],
                },
            );
            heap.intern(Draft::Num(number_draft(&value)))
        };
        let low = magnitude(1);
        let middle = magnitude(2);
        let high = magnitude(3);
        let absent = magnitude(4);
        let span = heap.intern(Draft::Range(low, high));
        let empty = heap.intern(Draft::Range(high, high));
        let reversed = heap.intern(Draft::Range(high, low));
        let (rows, values) = single_part_rows(&[span, empty, reversed, empty]);
        let (kept, marks) =
            Reservations::check_prefixes(|host| super::kept_rows(&heap, &rows, &values, host));
        assert_eq!(kept, [0]);
        assert_eq!(marks.get((1, 0, 0)), Some(0));
        let invalid = Reservations::check_prefixes(|host| {
            let bad = try_empty_parts(&heap, &rows, &values, host)?;
            assert!(host.sizes.len() > 1);
            Ok(bad)
        });
        assert_eq!(invalid, [empty, reversed, empty]);
        let index = Reservations::check_prefixes(|host| {
            super::try_keyed_index(&heap, &rows, &values, host)
        });
        assert_eq!(index.groups, [vec![0]]);
        assert_eq!(index.places, [(1, 0)]);
        let kept = Reservations::check_prefixes(|host| try_shape_of(&heap, span, host));
        assert!(matches!(kept, Shape::Span(a,b,_) if (a,b) == (low,high)));
        assert!(matches!(
            Reservations::check_prefixes(|host| try_shape_of(&heap, reversed, host)),
            Shape::Never
        ));
        assert!(Reservations::check_prefixes(|host| try_ends_before(
            &heap, span, high, host
        )));
        assert!(!Reservations::check_prefixes(|host| try_ends_before(
            &heap, span, middle, host
        )));
        let same = Reservations::check_prefixes(|host| {
            try_same_points(&heap, &[low, high, span], &[low, high, empty], &[2], host)
        });
        assert!(same);
        assert!(!Reservations::check_prefixes(|host| {
            try_same_points(&heap, &[low, high], &[low, middle], &[], host)
        }));
        let (rows, values) = single_part_rows(&[span]);
        let index = keyed_index(&heap, &rows, &values);
        let (bands, fields) = single_part_rows(&[high, span, middle, low]);
        let groups = [vec![0], vec![2], vec![3]];
        let next = [Some(1), Some(2), None];
        for (key, expected) in [(high, Some(0)), (low, Some(2)), (absent, None)] {
            let group = Reservations::check_prefixes(|host| {
                super::try_find_group(
                    &heap,
                    &bands,
                    &fields,
                    super::GroupChain {
                        groups: &groups,
                        next: &next,
                        head: Some(0),
                    },
                    &[key],
                    &[],
                    host,
                )
            });
            assert_eq!(group, expected);
        }
        let conflicts = Reservations::check_prefixes(|host| {
            let mut marked = [false; 4];
            super::try_group_marks(
                &heap,
                &bands,
                &fields,
                &[0, 1, 2, 3],
                &[0],
                &mut marked,
                host,
            )?;
            Ok(marked)
        });
        assert_eq!(conflicts, [false, true, true, true]);
        let ordered = Reservations::check_prefixes(|host| {
            super::try_conflict_rows(&heap, &bands, &fields, host)
        });
        assert_eq!(ordered, [1, 2, 3]);
        for (key, expected) in [(low, Some(0)), (middle, Some(0)), (high, None)] {
            let row = Reservations::check_prefixes(|host| {
                find_row(&heap, &index, &rows, &values, &[key], host)
            });
            assert_eq!(row, expected);
        }
    }

    #[test]
    fn a_duplicate_key_marks_each_of_its_rows() {
        let mut heap = Heap::new();
        let one = number(&mut heap, 1, 1);
        let two = number(&mut heap, 2, 1);
        let three = number(&mut heap, 3, 1);
        let (rows, vs) = single_part_rows(&[one, two, one, three, one]);
        assert_eq!(conflict_rows(&heap, &rows, &vs), vec![0, 2, 4]);
    }

    #[test]
    fn overlapping_ranges_mark_the_rows_that_overlap_another() {
        let mut heap = Heap::new();
        let mut at = Vec::new();
        let mut v = 0;
        while v <= 12 {
            at.push(number(&mut heap, v, 1));
            v += 1;
        }
        let wide = heap.intern(Draft::Range(at[0], at[10]));
        let early = heap.intern(Draft::Range(at[1], at[2]));
        let late = heap.intern(Draft::Range(at[11], at[12]));
        let middle = heap.intern(Draft::Range(at[5], at[6]));
        let touching = heap.intern(Draft::Range(at[10], at[11]));
        // `wide` overlaps `early` and `middle`, which overlap only `wide`; `touching` starts where
        // `wide` ends and ends where `late` starts, so it overlaps neither; the value 12 is past
        // the end of `late`, and the value 5 is in `wide` and `middle`.
        let (rows, vs) = single_part_rows(&[late, middle, touching, wide, early, at[12], at[5]]);
        assert_eq!(conflict_rows(&heap, &rows, &vs), vec![1, 3, 4, 6]);
    }

    #[test]
    fn rows_whose_keys_all_conflict_are_all_marked() {
        let mut heap = Heap::new();
        let one = number(&mut heap, 1, 1);
        let mut parts = Vec::new();
        let mut i = 0;
        while i < 100000 {
            parts.push(one);
            i += 1;
        }
        let (rows, vs) = single_part_rows(&parts);
        let marked = conflict_rows(&heap, &rows, &vs);
        assert_eq!(marked.len(), 100000);
        assert_eq!(marked[99999], 99999);
    }

    #[test]
    fn a_lookup_through_the_index_finds_the_row_of_the_search() {
        let mut heap = Heap::new();
        let mut s = Seeds(1181783497276652981);
        let mut trial = 0;
        let mut hits = 0;
        while trial < 1000 {
            let n = s.next(30) as usize;
            let (all, all_vs) = rows(&mut heap, &mut s, n);
            // the rows that conflict with no row kept before them: a table that `index` makes
            let mut kept: Vec<Row> = Vec::new();
            let mut i = 0;
            while i < all.len() {
                let mut free = true;
                let mut j = 0;
                while free && j < kept.len() {
                    free = !conflict(&heap, key_of(&all_vs, &all[i]), key_of(&all_vs, &kept[j]));
                    j += 1;
                }
                if free {
                    kept.push(all[i]);
                }
                i += 1;
            }
            let index = keyed_index(&heap, &kept, &all_vs);
            let mut probe = 0;
            while probe < 30 {
                let len = 1 + s.next(3) as usize;
                let mut keys = Vec::new();
                let mut k = 0;
                while k < len {
                    keys.push(scalar(&mut heap, &mut s));
                    k += 1;
                }
                assert!(scalar_keys(&heap, &keys));
                let ks: Vec<_> = keys
                    .iter()
                    .map(|k| sc_of(&heap, *k).expect("the probe values are scalars"))
                    .collect();
                let mut expected = None;
                let mut r = 0;
                while expected.is_none() && r < kept.len() {
                    let parts = key_of(&all_vs, &kept[r]);
                    if parts.len() == ks.len()
                        && parts
                            .iter()
                            .zip(&ks)
                            .all(|(p, s)| part_matches(&heap, *p, s))
                    {
                        expected = Some(r);
                    }
                    r += 1;
                }
                let got = find_row(&heap, &index, &kept, &all_vs, &keys, &mut Direct).unwrap();
                assert_eq!(got, expected);
                if expected.is_some() {
                    hits += 1;
                }
                probe += 1;
            }
            trial += 1;
        }
        assert!(hits > 1000);
    }

    /// Two rows whose keys have a range at the first of two places.
    fn rows_with_a_range_before_the_last_place(heap: &mut Heap) -> (Vec<Row>, Vec<usize>) {
        let lo = number(heap, 1, 1);
        let hi = number(heap, 5, 1);
        let range = heap.intern(Draft::Range(lo, hi));
        let last = number(heap, 9, 1);
        let rows = vec![
            Row {
                instance: 7000,
                key_start: 0,
                key_len: 2,
            },
            Row {
                instance: 7001,
                key_start: 2,
                key_len: 2,
            },
        ];
        (rows, vec![range, last, range, last])
    }

    #[test]
    fn leading_range_conflicts_mark_both_rows() {
        let mut heap = Heap::new();
        let (rows, vs) = rows_with_a_range_before_the_last_place(&mut heap);
        assert_eq!(conflict_rows(&heap, &rows, &vs), [0, 1]);
    }

    #[test]
    fn leading_range_lookup_preserves_declared_order() {
        let mut heap = Heap::new();
        let (rows, vs) = rows_with_a_range_before_the_last_place(&mut heap);
        let index = keyed_index(&heap, &rows[..1], &vs);
        let point = number(&mut heap, 2, 1);
        assert_eq!(
            find_row(&heap, &index, &rows[..1], &vs, &[point, vs[1]], &mut Direct).unwrap(),
            Some(0)
        );
        assert_eq!(
            find_row(&heap, &index, &rows[..1], &vs, &[vs[1], point], &mut Direct).unwrap(),
            None
        );
    }
}
