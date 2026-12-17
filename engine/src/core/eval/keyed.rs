//! Tables with keys: Lean `Program.parseRows`, `keyPlaces`, `keyedOut`,
//! `lookupOut`, `conflictKeys`, `emptyParts`, `Distinct`.

use crate::eval::cells::{
    instance_definition, instance_of_value, member_place, value_bool, value_inst,
};
use crate::eval::context::Ctx;
use crate::eval::copies::{copy_ids, one_id};
use crate::eval::heap::mix;
use crate::eval::heap::{Cell, Draft, Heap, Requirement, Row};
use crate::eval::orders::{
    empty_part, mix_scalar, op_cmp, part_matches, sc_kind, sc_of, sorted_positions,
};
use crate::eval::outcome::{Outcome, Place};
use crate::eval::outcomes::{raise, raise_all};
use crate::eval::table::KeyTable;
use crate::math::orders::Order;
use crate::primitives::Sc;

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
    let d = instance_definition(heap, instance);
    match ctx.definition(d) {
        None => panic!("BUG: the instance of a key has its definition"),
        Some(definition) => match ctx.member_expr(d, definition.key[m]) {
            None => panic!("BUG: a member of a key is a member of the definition"),
            Some(e) => member_place(heap, instance, definition.key[m], e),
        },
    }
}

/// The rows that a flat list of values is: an instance, then the parts of its key: Lean
/// `Program.parseRows`.
pub fn parse_rows(ctx: Ctx, heap: &Heap, vs: &[usize]) -> Option<Vec<Row>> {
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
                        rows.push(Row {
                            instance,
                            key_start: i + 1,
                            key_len: n,
                        });
                        i += 1 + n;
                    }
                }
            },
        }
    }
    if ok {
        Some(rows)
    } else {
        None
    }
}

/// The parts of the key of a row: its ids among the values of the table.
fn key_of<'a>(vs: &'a [usize], row: &Row) -> &'a [usize] {
    &vs[row.key_start..row.key_start + row.key_len]
}

/// The parts of a key that are ranges containing no value, after the parts found so far.
fn with_empty_parts(heap: &Heap, found: Vec<usize>, key: &[usize]) -> Vec<usize> {
    let mut parts = found;
    let mut k = 0;
    while k < key.len() {
        if empty_part(heap, key[k]) {
            parts.push(key[k]);
        }
        k += 1;
    }
    parts
}

/// The ranges that contain no value among the key parts of rows, in order: Lean `emptyParts`.
fn empty_parts(heap: &Heap, rows: &[Row], vs: &[usize]) -> Vec<usize> {
    let mut parts = Vec::new();
    let mut i = 0;
    while i < rows.len() {
        parts = with_empty_parts(heap, parts, key_of(vs, &rows[i]));
        i += 1;
    }
    parts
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

/// The shape of a part of a key.
fn shape_of(heap: &Heap, part: usize) -> Shape {
    match &heap.cells[part] {
        Cell::Range(lo, hi) => match (sc_kind(heap, *lo), sc_kind(heap, *hi)) {
            (Some(a), Some(b)) => {
                if a == b && matches!(op_cmp(heap, *lo, *hi), Some(Order::Less)) {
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

/// A key of a planned program has a range only at its last place (Lean `Program.KeyOk`,
/// `KeyPartOk`).
fn check_range_last(heap: &Heap, key: &[usize]) {
    let mut k = 0;
    while k + 1 < key.len() {
        if let Cell::Range(_, _) = &heap.cells[key[k]] {
            panic!("BUG: a key has a range only at its last place");
        }
        k += 1;
    }
}

/// Whether a part of a key matches some scalar.
fn matches_some(heap: &Heap, part: usize) -> bool {
    !matches!(shape_of(heap, part), Shape::Never)
}

/// The kind and the start of a part that matches some scalar.
fn kind_and_start(heap: &Heap, part: usize) -> (usize, usize) {
    match shape_of(heap, part) {
        Shape::Point(v, k) => (k, v),
        Shape::Span(lo, _, k) => (k, lo),
        Shape::Never => panic!("BUG: a part of a kept row matches some scalar"),
    }
}

/// Whether no scalar at or after `start` matches a part that matches some scalar: a range ends
/// at or before it, and a value is before it.
fn ends_before(heap: &Heap, part: usize, start: usize) -> bool {
    match shape_of(heap, part) {
        Shape::Point(v, _) => matches!(op_cmp(heap, v, start), Some(Order::Less)),
        Shape::Span(_, hi, _) => !matches!(op_cmp(heap, hi, start), Some(Order::Greater)),
        Shape::Never => panic!("BUG: a part of a kept row matches some scalar"),
    }
}

/// The scalar at which a part that matches some scalar ends: a value is its own end, and a range
/// ends at its end.
fn end_of(heap: &Heap, part: usize) -> usize {
    match shape_of(heap, part) {
        Shape::Point(v, _) => v,
        Shape::Span(_, hi, _) => hi,
        Shape::Never => panic!("BUG: a part of a kept row matches some scalar"),
    }
}

/// The members of a group whose keys have their ranges at one place `p`, of one kind there: each
/// whose part at `p` overlaps the part of another member (the other parts are equal values) is
/// marked. A sweep in the order of the starts of the parts: a member overlaps a member before it
/// exactly when the latest end before it does not end before its start, and a member after it
/// exactly when it does not end before the next start. The cost is that of the sort.
fn sweep_group(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    members: &[usize],
    p: usize,
    marked: &mut [bool],
) {
    let mut starts = Vec::new();
    let mut i = 0;
    while i < members.len() {
        starts.push(kind_and_start(heap, key_of(vs, &rows[members[i]])[p]).1);
        i += 1;
    }
    let order = sorted_positions(heap, false, &starts);
    let mut latest: Option<usize> = None;
    let mut k = 0;
    while k < order.len() {
        let r = members[order[k]];
        let part = key_of(vs, &rows[r])[p];
        let before = match latest {
            None => false,
            Some(l) => !ends_before(heap, l, starts[order[k]]),
        };
        let after = k + 1 < order.len() && !ends_before(heap, part, starts[order[k + 1]]);
        if before || after {
            marked[r] = true;
        }
        latest = match latest {
            None => Some(part),
            Some(l) => {
                if ends_before(heap, l, end_of(heap, part)) {
                    Some(part)
                } else {
                    Some(l)
                }
            }
        };
        k += 1;
    }
}

/// The members of a group whose keys conflict with the key of another member, marked. With no
/// ranges every two members conflict, so all are marked when there are two or more; with ranges
/// at one place, the sweep marks them for each kind of part there. A key of a planned program has
/// a range only at its last place (Lean `Program.KeyOk`, `KeyPartOk`).
fn group_marks(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    members: &[usize],
    ranges: &[usize],
    marked: &mut [bool],
) {
    if ranges.is_empty() {
        if members.len() > 1 {
            let mut i = 0;
            while i < members.len() {
                marked[members[i]] = true;
                i += 1;
            }
        }
    } else if ranges.len() == 1 {
        let p = ranges[0];
        let mut kind = 0;
        while kind < 4 {
            let mut of_kind = Vec::new();
            let mut i = 0;
            while i < members.len() {
                if kind_and_start(heap, key_of(vs, &rows[members[i]])[p]).0 == kind {
                    of_kind.push(members[i]);
                }
                i += 1;
            }
            sweep_group(heap, rows, vs, &of_kind, p, marked);
            kind += 1;
        }
    } else {
        panic!("BUG: a key has a range only at its last place");
    }
}

/// The places of a key of length `len` that are a range that matches some scalar in some kept
/// row of that length, in order.
fn range_places(marks: &KeyTable, len: usize) -> Vec<usize> {
    let mut places = Vec::new();
    let mut k = 0;
    while k < len {
        if marks.get((len, k, 0)).is_some() {
            places.push(k);
        }
        k += 1;
    }
    places
}

/// Whether two kept keys of one length have equal values at every place that is no range place.
fn same_points(heap: &Heap, a: &[usize], b: &[usize], ranges: &[usize]) -> bool {
    let mut same = a.len() == b.len();
    let mut r = 0;
    let mut k = 0;
    while same && k < a.len() {
        if r < ranges.len() && ranges[r] == k {
            r += 1;
        } else {
            same = matches!(op_cmp(heap, a[k], b[k]), Some(Order::Equal));
        }
        k += 1;
    }
    same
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

/// The indexes of the rows whose key conflicts with the key of another row, in the order of the
/// rows: Lean `conflictKeys`. A row with a part that matches no scalar conflicts with none. The
/// kept rows go into groups of one key length and equal values at the places that are a range in
/// no kept row of that length (found through a table on the hash of those values), since keys
/// conflict only within a group. The rows of each group that conflict are marked by
/// `group_marks`, and the marked rows are then listed in order.
fn conflict_rows(heap: &Heap, rows: &[Row], vs: &[usize]) -> Vec<usize> {
    let mut kept = Vec::new();
    let mut marks = KeyTable::new();
    let mut i = 0;
    while i < rows.len() {
        let key = key_of(vs, &rows[i]);
        check_range_last(heap, key);
        let mut ok = true;
        let mut k = 0;
        while ok && k < key.len() {
            ok = matches_some(heap, key[k]);
            k += 1;
        }
        if ok {
            kept.push(i);
            let mut k = 0;
            while k < key.len() {
                if let Shape::Span(_, _, _) = shape_of(heap, key[k]) {
                    marks.insert((key.len(), k, 0), 0);
                }
                k += 1;
            }
        }
        i += 1;
    }
    let mut groups: Vec<Vec<usize>> = Vec::new();
    let mut next: Vec<Option<usize>> = Vec::new();
    let mut firsts = KeyTable::new();
    let mut i = 0;
    while i < kept.len() {
        let key = key_of(vs, &rows[kept[i]]);
        let ranges = range_places(&marks, key.len());
        let h = hash_points(heap, key, &ranges);
        let head = firsts.get((h, key.len(), 0));
        let mut at = head;
        let mut found = None;
        let mut looking = true;
        while looking {
            match at {
                None => looking = false,
                Some(g) => {
                    if same_points(heap, key_of(vs, &rows[groups[g][0]]), key, &ranges) {
                        found = Some(g);
                        looking = false;
                    } else {
                        at = next[g];
                    }
                }
            }
        }
        match found {
            Some(g) => groups[g].push(kept[i]),
            None => {
                let g = groups.len();
                groups.push(one_id(kept[i]));
                match head {
                    None => {
                        next.push(None);
                        firsts.insert((h, key.len(), 0), g);
                    }
                    Some(first) => {
                        next.push(next[first]);
                        next[first] = Some(g);
                    }
                }
            }
        }
        i += 1;
    }
    let mut marked = Vec::new();
    let mut i = 0;
    while i < rows.len() {
        marked.push(false);
        i += 1;
    }
    let mut g = 0;
    while g < groups.len() {
        let len = key_of(vs, &rows[groups[g][0]]).len();
        let ranges = range_places(&marks, len);
        group_marks(heap, rows, vs, &groups[g], &ranges, &mut marked);
        g += 1;
    }
    let mut conflicting = Vec::new();
    let mut i = 0;
    while i < marked.len() {
        if marked[i] {
            conflicting.push(i);
        }
        i += 1;
    }
    conflicting
}

/// `unique` and `index`: Lean `keyedOut`.
pub fn keyed_out(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    index: bool,
    vs: &[usize],
) -> Option<Outcome> {
    match parse_rows(ctx, heap, vs) {
        None => None,
        Some(rows) => keyed_rows(ctx, heap, frame, index, rows, vs),
    }
}

/// The outcome for the rows of `unique` and `index`.
fn keyed_rows(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    index: bool,
    rows: Vec<Row>,
    vs: &[usize],
) -> Option<Outcome> {
    let empties = empty_parts(heap, &rows, vs);
    let conflicting = conflict_rows(heap, &rows, vs);
    let distinct = conflicting.is_empty();
    if !empties.is_empty() || (index && !distinct) {
        let mut reqs = Vec::new();
        let mut i = 0;
        while i < empties.len() {
            reqs.push(Requirement::KeyContainsValue(empties[i]));
            i += 1;
        }
        if index {
            let mut c = 0;
            while c < conflicting.len() {
                reqs.push(Requirement::KeysDistinct(copy_ids(key_of(
                    vs,
                    &rows[conflicting[c]],
                ))));
                c += 1;
            }
        }
        raise_all(ctx, heap, frame, &reqs)
    } else if distinct {
        if index {
            Some(Outcome::Val(intern_table(heap, &rows, vs)))
        } else {
            Some(Outcome::Val(value_bool(heap, true)))
        }
    } else {
        Some(Outcome::Val(value_bool(heap, false)))
    }
}

/// The scalars of values, none when a value has none.
fn scalars_of(heap: &Heap, vs: &[usize]) -> Option<Vec<Sc>> {
    let mut scalars = Vec::new();
    let mut i = 0;
    while i < vs.len() {
        match sc_of(heap, vs[i]) {
            Some(x) => scalars.push(x),
            None => return None,
        }
        i += 1;
    }
    Some(scalars)
}

/// Whether every part of a key matches its scalar, with as many scalars as parts.
fn key_matches(heap: &Heap, key: &[usize], ks: &[Sc]) -> bool {
    let mut ok = key.len() == ks.len();
    let mut i = 0;
    while ok && i < key.len() {
        ok = part_matches(heap, key[i], &ks[i]);
        i += 1;
    }
    ok
}

/// The index of a table with keys for `lookup`, made with the table. A row whose key has a part
/// that matches no scalar matches nothing and is in no group. A row whose key has no range is in
/// a group of the hash of its values (with the place 0 and the kind 0); one whose key has one
/// range, at the place `p`, in a group of the hash of the values at its other places, `p + 1` and
/// the kind of the range, its rows in the order of the starts of their ranges. A key of a planned
/// program has a range only at its last place (Lean `Program.KeyOk`, `KeyPartOk`). Groups of one
/// key of `firsts` are a chain through `next`; `places` holds the key lengths and the places of
/// the ranges of the groups, each once.
pub struct KeyedIndex {
    pub firsts: KeyTable,
    pub groups: Vec<Vec<usize>>,
    pub next: Vec<Option<usize>>,
    pub places: Vec<(usize, usize)>,
    pub place_index: KeyTable,
}

/// The group of a row in an index: the first group of the chain of its key whose first row has the
/// same values at the places that are no range, made when there is none.
fn group_of(
    heap: &Heap,
    index: &mut KeyedIndex,
    rows: &[Row],
    vs: &[usize],
    key: (usize, usize, usize),
    row: usize,
    ranges: &[usize],
) -> usize {
    let head = index.firsts.get(key);
    let mut at = head;
    let mut found = None;
    let mut looking = true;
    while looking {
        match at {
            None => looking = false,
            Some(g) => {
                let first = key_of(vs, &rows[index.groups[g][0]]);
                if same_points(heap, first, key_of(vs, &rows[row]), ranges) {
                    found = Some(g);
                    looking = false;
                } else {
                    at = index.next[g];
                }
            }
        }
    }
    match found {
        Some(g) => g,
        None => {
            let g = index.groups.len();
            index.groups.push(Vec::new());
            match head {
                None => {
                    index.next.push(None);
                    index.firsts.insert(key, g);
                }
                Some(first) => {
                    index.next.push(index.next[first]);
                    index.next[first] = Some(g);
                }
            }
            g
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

/// The index of the rows of a table for `lookup`.
pub fn keyed_index(heap: &Heap, rows: &[Row], vs: &[usize]) -> KeyedIndex {
    let mut index = KeyedIndex {
        firsts: KeyTable::new(),
        groups: Vec::new(),
        next: Vec::new(),
        places: Vec::new(),
        place_index: KeyTable::new(),
    };
    let mut spans: Vec<Option<usize>> = Vec::new();
    let mut i = 0;
    while i < rows.len() {
        let key = key_of(vs, &rows[i]);
        check_range_last(heap, key);
        let mut ok = true;
        let mut ranges = Vec::new();
        let mut k = 0;
        while ok && k < key.len() {
            match shape_of(heap, key[k]) {
                Shape::Never => ok = false,
                Shape::Span(_, _, _) => ranges.push(k),
                Shape::Point(_, _) => {}
            }
            k += 1;
        }
        if ok {
            if ranges.is_empty() {
                let h = hash_points(heap, key, &ranges);
                let g = group_of(heap, &mut index, rows, vs, (h, 0, 0), i, &ranges);
                index.groups[g].push(i);
                if g == spans.len() {
                    spans.push(None);
                }
            } else if ranges.len() == 1 {
                let p = ranges[0];
                let h = hash_points(heap, key, &ranges);
                let kind = kind_and_start(heap, key[p]).0;
                let g = group_of(heap, &mut index, rows, vs, (h, p + 1, kind), i, &ranges);
                index.groups[g].push(i);
                if g == spans.len() {
                    spans.push(Some(p));
                }
                if index.place_index.insert((key.len(), p, 0), 0) {
                    index.places.push((key.len(), p));
                }
            } else {
                panic!("BUG: a key has a range only at its last place");
            }
        }
        i += 1;
    }
    let mut g = 0;
    while g < index.groups.len() {
        if let Some(p) = spans[g] {
            let members = &index.groups[g];
            let mut starts = Vec::new();
            let mut m = 0;
            while m < members.len() {
                starts.push(kind_and_start(heap, key_of(vs, &rows[members[m]])[p]).1);
                m += 1;
            }
            let order = sorted_positions(heap, false, &starts);
            let mut sorted = Vec::new();
            let mut m = 0;
            while m < order.len() {
                sorted.push(members[order[m]]);
                m += 1;
            }
            index.groups[g] = sorted;
        }
        g += 1;
    }
    index
}

/// The first row of a group whose key matches the scalars: the group's first row when its key has
/// no range.
fn match_in_group(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    members: &[usize],
    ks: &[Sc],
) -> Option<usize> {
    if !members.is_empty() && key_matches(heap, key_of(vs, &rows[members[0]]), ks) {
        Some(members[0])
    } else {
        None
    }
}

/// The row of a group of keys with a range at `p`, ordered by the starts of their ranges, that
/// matches the scalars: the last row whose range starts at or before the value at `p`, when its
/// key matches.
fn match_in_spans(
    heap: &Heap,
    rows: &[Row],
    vs: &[usize],
    members: &[usize],
    keys: &[usize],
    ks: &[Sc],
    p: usize,
) -> Option<usize> {
    let mut lo = 0;
    let mut hi = members.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let start = kind_and_start(heap, key_of(vs, &rows[members[mid]])[p]).1;
        if matches!(op_cmp(heap, start, keys[p]), Some(Order::Greater)) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    if lo > 0 && key_matches(heap, key_of(vs, &rows[members[lo - 1]]), ks) {
        Some(members[lo - 1])
    } else {
        None
    }
}

/// The groups of the chain of a key of the index: the first match in them.
fn match_in_chain(
    heap: &Heap,
    index: &KeyedIndex,
    rows: &[Row],
    vs: &[usize],
    key: (usize, usize, usize),
    keys: &[usize],
    ks: &[Sc],
) -> Option<usize> {
    let mut at = index.firsts.get(key);
    let mut found = None;
    while found.is_none() && at.is_some() {
        let g = at.expect("BUG: a group of the chain is being looked at");
        found = if key.1 == 0 {
            match_in_group(heap, rows, vs, &index.groups[g], ks)
        } else {
            match_in_spans(heap, rows, vs, &index.groups[g], keys, ks, key.1 - 1)
        };
        at = index.next[g];
    }
    found
}

/// The row whose key matches the scalars of the values, through the index: the keys of the
/// rows of a table that `index` made conflict with none other (Lean `Distinct`), so at most one
/// row matches, and the index finds it when there is one.
fn find_row(
    heap: &Heap,
    index: &KeyedIndex,
    rows: &[Row],
    vs: &[usize],
    keys: &[usize],
    ks: &[Sc],
) -> Option<usize> {
    let mut found = match_in_chain(
        heap,
        index,
        rows,
        vs,
        (hash_points(heap, keys, &[]), 0, 0),
        keys,
        ks,
    );
    let mut i = 0;
    while found.is_none() && i < index.places.len() {
        let (len, p) = index.places[i];
        if len == keys.len() {
            if let Some(kind) = sc_kind(heap, keys[p]) {
                let h = hash_points(heap, keys, &[p]);
                found = match_in_chain(heap, index, rows, vs, (h, p + 1, kind), keys, ks);
            }
        }
        i += 1;
    }
    found
}

/// The instance of the row whose key matches the values: Lean `lookupOut`. The rows are read in
/// place, through the index made with the table.
pub fn lookup_out(ctx: Ctx, heap: &mut Heap, frame: usize, vs: &[usize]) -> Option<Outcome> {
    if vs.is_empty() {
        return None;
    }
    let (r, v) = match &heap.cells[vs[0]] {
        Cell::Keyed(r, v) => (*r, *v),
        _ => return None,
    };
    let keys = &vs[1..vs.len()];
    let found = match scalars_of(heap, keys) {
        None => return None,
        Some(ks) => {
            let at = match heap.lookup_of.get((vs[0], 0, 0)) {
                Some(at) => at,
                None => panic!("BUG: a table with keys has its index"),
            };
            find_row(
                heap,
                &heap.lookups[at],
                heap.rows_of(r),
                heap.ids_of(v),
                keys,
                &ks,
            )
        }
    };
    match found {
        Some(row) => {
            let instance = heap.rows_of(r)[row].instance;
            Some(Outcome::Val(value_inst(heap, instance)))
        }
        None => Some(raise(ctx, heap, frame, Requirement::Match(copy_ids(keys)))),
    }
}

#[cfg(test)]
mod tests {
    use super::{conflict_rows, find_row, key_matches, key_of, keyed_index, scalars_of};
    use crate::eval::heap::{number_draft, Draft, Heap, MeasDraft, Row};
    use crate::eval::orders::conflict;
    use crate::math::{naturals, rationals};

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

    /// Random rows: a key length of 1 or 2 (rarely 3), a range at no place or at the last place,
    /// as a planned program has them (Lean `Program.KeyOk`): no range in any row, a range in every
    /// row, or a range in some rows.
    fn rows(heap: &mut Heap, s: &mut Seeds, n: usize) -> (Vec<Row>, Vec<usize>) {
        let mut rows = Vec::new();
        let mut vs = Vec::new();
        let shape = s.next(4);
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
                    _ => k + 1 == len && s.next(2) == 0,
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
    #[test]
    fn exact_keys_match_across_bases_and_sort_stably() {
        use crate::eval::cells::value_of_operand;
        use crate::eval::orders::sorted_positions;
        use crate::math::{biquadratic, quadratic};
        use crate::primitives::{Operand, Sc};

        let mut heap = Heap::new();
        let root = |n| quadratic::root(rationals::from_i64(n)).unwrap();
        let pair = |a, b| biquadratic::pair(&root(a), &root(b), false).unwrap();
        let mut store = |sc| {
            value_of_operand(
                &mut heap,
                Operand {
                    sc,
                    dimension: Vec::new(),
                },
            )
        };
        let sum = store(Sc::Pair(Box::new(pair(2, 3))));
        let swapped = store(Sc::Pair(Box::new(pair(3, 2))));
        let other = store(Sc::Pair(Box::new(pair(5, 7))));
        let eight = store(Sc::Radical(Box::new(root(8))));
        let twice = quadratic::add(root(2), &root(2)).unwrap();
        let double = store(Sc::Radical(Box::new(twice)));
        let square = biquadratic::multiply(&pair(2, 3), &pair(2, 3)).unwrap();
        let mixed = store(Sc::Pair(Box::new(square)));
        let mut single = root(6);
        single.constant = rationals::from_i64(5);
        single.coefficient = rationals::from_i64(2);
        let same = store(Sc::Radical(Box::new(single)));
        let three = number(&mut heap, 3, 1);
        let all = [mixed, sum, eight, other, three, double, swapped, same];
        assert_eq!(
            sorted_positions(&heap, false, &all),
            [2, 5, 4, 1, 6, 3, 0, 7]
        );
        let (rows, vs) = single_part_rows(&all);
        assert_eq!(conflict_rows(&heap, &rows, &vs), [0, 1, 2, 5, 6, 7]);
        let (rows, vs) = single_part_rows(&all[..5]);
        let index = keyed_index(&heap, &rows, &vs);
        for (key, row) in [(same, 0), (swapped, 1), (double, 2)] {
            let scalars = scalars_of(&heap, &[key]).unwrap();
            assert_eq!(
                find_row(&heap, &index, &rows, &vs, &[key], &scalars),
                Some(row)
            );
        }
    }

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
                let ks = scalars_of(&heap, &keys).expect("the probe values are scalars");
                let mut expected = None;
                let mut r = 0;
                while expected.is_none() && r < kept.len() {
                    if key_matches(&heap, key_of(&all_vs, &kept[r]), &ks) {
                        expected = Some(r);
                    }
                    r += 1;
                }
                let got = find_row(&heap, &index, &kept, &all_vs, &keys, &ks);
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
    #[should_panic(expected = "BUG: a key has a range only at its last place")]
    fn the_conflicts_of_a_key_with_a_range_before_its_last_place_are_a_bug() {
        let mut heap = Heap::new();
        let (rows, vs) = rows_with_a_range_before_the_last_place(&mut heap);
        conflict_rows(&heap, &rows, &vs);
    }

    #[test]
    #[should_panic(expected = "BUG: a key has a range only at its last place")]
    fn the_index_of_a_key_with_a_range_before_its_last_place_is_a_bug() {
        let mut heap = Heap::new();
        let (rows, vs) = rows_with_a_range_before_the_last_place(&mut heap);
        keyed_index(&heap, &rows, &vs);
    }
}
