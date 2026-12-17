//! The tables of the query: sets of ids, the record of a place with its `Rep`
//! and the join of two of them, the table of the records of places, and the table of the depth
//! of the values of the heap (`Value.DepthLE`). No `std` `HashMap`: every index is a `KeyTable`,
//! and every set keeps the order its ids were added in.

use crate::eval::heap::{Cell, Heap, Req};
use crate::eval::outcome::{Outcome, Place};
use crate::eval::table::KeyTable;

/// A finite set of ids: the ids in the order they were first added, and an index from an id
/// `(id, 0, 0)` to its position.
pub struct IdSet {
    pub items: Vec<usize>,
    pub index: KeyTable,
}

impl IdSet {
    pub fn new() -> IdSet {
        IdSet {
            items: Vec::new(),
            index: KeyTable::new(),
        }
    }

    /// Whether the set holds an id.
    pub fn contains(&self, id: usize) -> bool {
        self.index.get((id, 0, 0)).is_some()
    }

    /// Add an id. Whether the set did not hold it.
    pub fn insert(&mut self, id: usize) -> bool {
        let added = self.index.insert((id, 0, 0), self.items.len());
        if added {
            self.items.push(id);
        }
        added
    }

    /// The number of ids.
    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// Add every id of another set, in its order. Whether an id was added.
    pub fn insert_all(&mut self, other: &IdSet) -> bool {
        let mut added = false;
        let mut i = 0;
        while i < other.items.len() {
            if self.insert(other.items[i]) {
                added = true;
            }
            i += 1;
        }
        added
    }

    /// A set with the same ids in the same order.
    pub fn copy(&self) -> IdSet {
        let mut s = IdSet::new();
        s.insert_all(self);
        s
    }

    /// The union: the ids of `a` in their order, then those of `b` that `a` lacks.
    pub fn union(a: &IdSet, b: &IdSet) -> IdSet {
        let mut s = a.copy();
        s.insert_all(b);
        s
    }

    /// Two sets hold the same ids, in whatever order.
    pub fn same(a: &IdSet, b: &IdSet) -> bool {
        let mut same = a.len() == b.len();
        let mut i = 0;
        while same && i < a.items.len() {
            same = b.contains(a.items[i]);
            i += 1;
        }
        same
    }
}

impl Default for IdSet {
    fn default() -> IdSet {
        IdSet::new()
    }
}

/// What a set of outcomes holds besides violations and rigid values: its lists and tables, its
/// instance values, and its other values that are not rigid (ranges with an end that is not rigid).
/// Every id is a value id of the heap. A `Top` set holds no lists: its lists are the family of its
/// place, which no rule looks into, so they are not stored (`Parts::at_top`).
pub struct Parts {
    pub lists: IdSet,
    pub insts: IdSet,
    pub other: IdSet,
}

impl Parts {
    /// No list, no instance, no other value.
    pub fn empty() -> Parts {
        Parts {
            lists: IdSet::new(),
            insts: IdSet::new(),
            other: IdSet::new(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.lists.is_empty() && self.insts.is_empty() && self.other.is_empty()
    }

    pub fn copy(&self) -> Parts {
        Parts {
            lists: self.lists.copy(),
            insts: self.insts.copy(),
            other: self.other.copy(),
        }
    }

    /// The parts of the union of two sets of outcomes.
    pub fn join(a: &Parts, b: &Parts) -> Parts {
        Parts {
            lists: IdSet::union(&a.lists, &b.lists),
            insts: IdSet::union(&a.insts, &b.insts),
            other: IdSet::union(&a.other, &b.other),
        }
    }

    /// The parts of a `Top` set: the same instances and other values, and no lists.
    pub fn at_top(p: &Parts) -> Parts {
        Parts {
            lists: IdSet::new(),
            insts: p.insts.copy(),
            other: p.other.copy(),
        }
    }

    /// Two parts stand for the same values: the same sets.
    pub fn same(a: &Parts, b: &Parts) -> bool {
        IdSet::same(&a.lists, &b.lists)
            && IdSet::same(&a.insts, &b.insts)
            && IdSet::same(&a.other, &b.other)
    }
}

impl Default for Parts {
    fn default() -> Parts {
        Parts::empty()
    }
}

/// The outcomes a place may have, closed under `MayOut.free` and `MayOut.split`.
///
/// - `Top(p)`: every violation, every rigid value, the instances and other values of `p`, and the
///   lists of the place (its family, not stored: `p.lists` is empty): the place may have a
///   `present` source (`MayBePresent`).
/// - `Single(r)`: exactly the rigid value `r`.
/// - `Plain(final, p)`: no rigid value and no `present` source: a violation (each of whose sources
///   is final) when `final`, and the values of `p`.
pub enum Rep {
    Top(Parts),
    Single(usize),
    Plain(bool, Parts),
}

impl Rep {
    /// No outcome.
    pub fn empty() -> Rep {
        Rep::Plain(false, Parts::empty())
    }

    pub fn is_empty(&self) -> bool {
        match self {
            Rep::Plain(f, p) => !*f && p.is_empty(),
            _ => false,
        }
    }

    /// Whether the place may have a `present` source (`MayBePresent`).
    pub fn is_top(&self) -> bool {
        matches!(self, Rep::Top(_))
    }

    pub fn copy(&self) -> Rep {
        match self {
            Rep::Top(p) => Rep::Top(p.copy()),
            Rep::Single(r) => Rep::Single(*r),
            Rep::Plain(f, p) => Rep::Plain(*f, p.copy()),
        }
    }

    /// `⊔`: the union of two closed sets of outcomes, closed again. A `Top` side gives `Top`
    /// (`free`); two different rigid values are apart, and so are a rigid value and any outcome
    /// that is not it (`split`), which give `Top`; two sets with no rigid value stay without one.
    pub fn join(a: &Rep, b: &Rep) -> Rep {
        match (a, b) {
            (Rep::Top(p), Rep::Top(q)) => Rep::Top(Parts::at_top(&Parts::join(p, q))),
            (Rep::Top(p), Rep::Single(_)) => Rep::Top(Parts::at_top(p)),
            (Rep::Single(_), Rep::Top(q)) => Rep::Top(Parts::at_top(q)),
            (Rep::Top(p), Rep::Plain(_, q)) => Rep::Top(Parts::at_top(&Parts::join(p, q))),
            (Rep::Plain(_, p), Rep::Top(q)) => Rep::Top(Parts::at_top(&Parts::join(p, q))),
            (Rep::Single(r), Rep::Single(s)) => {
                if *r == *s {
                    Rep::Single(*r)
                } else {
                    Rep::Top(Parts::empty())
                }
            }
            (Rep::Single(r), Rep::Plain(f, q)) => {
                if !*f && q.is_empty() {
                    Rep::Single(*r)
                } else {
                    Rep::Top(Parts::at_top(q))
                }
            }
            (Rep::Plain(f, p), Rep::Single(s)) => {
                if !*f && p.is_empty() {
                    Rep::Single(*s)
                } else {
                    Rep::Top(Parts::at_top(p))
                }
            }
            (Rep::Plain(f, p), Rep::Plain(g, q)) => Rep::Plain(*f || *g, Parts::join(p, q)),
        }
    }

    /// Two reps stand for the same set of outcomes.
    pub fn same(a: &Rep, b: &Rep) -> bool {
        match (a, b) {
            (Rep::Top(p), Rep::Top(q)) => Parts::same(p, q),
            (Rep::Single(r), Rep::Single(s)) => *r == *s,
            (Rep::Plain(f, p), Rep::Plain(g, q)) => *f == *g && Parts::same(p, q),
            _ => false,
        }
    }

    /// The closed set of one outcome: a rigid value is `Single`; a list or a table, an instance
    /// value and any other value are themselves; a violation with a `present` source is `Top`, any
    /// other violation `Plain(true)`.
    pub fn of_outcome(heap: &Heap, o: Outcome) -> Rep {
        match o {
            Outcome::Violation(v) => {
                if has_present(heap, v) {
                    Rep::Top(Parts::empty())
                } else {
                    Rep::Plain(true, Parts::empty())
                }
            }
            Outcome::Val(v) => {
                if is_rigid(heap, v) {
                    Rep::Single(v)
                } else {
                    let mut p = Parts::empty();
                    match &heap.cells[v] {
                        Cell::List(_) | Cell::Keyed(_, _) => {
                            p.lists.insert(v);
                        }
                        Cell::Inst(_) => {
                            p.insts.insert(v);
                        }
                        Cell::Range(_, _) => {
                            p.other.insert(v);
                        }
                        _ => panic!("BUG: an outcome value is a value cell"),
                    }
                    Rep::Plain(false, p)
                }
            }
        }
    }

    /// The rep with one more outcome.
    pub fn add(heap: &Heap, rep: &Rep, o: Outcome) -> Rep {
        let one = Rep::of_outcome(heap, o);
        Rep::join(rep, &one)
    }
}

impl Default for Rep {
    fn default() -> Rep {
        Rep::empty()
    }
}

/// A value is rigid (`Value.Rigid`): a value that a primitive reads (`view`, `operand_of`), or a
/// range of rigid values. The ends of ranges are read from a stack, without recursion.
pub fn is_rigid(heap: &Heap, value: usize) -> bool {
    let mut stack = Vec::new();
    stack.push(value);
    let mut rigid = true;
    while rigid && !stack.is_empty() {
        let n = stack.len();
        let v = stack[n - 1];
        stack.resize(n - 1, v);
        match &heap.cells[v] {
            Cell::Bool(_)
            | Cell::Num(_)
            | Cell::Radical(_, _)
            | Cell::Pair(_, _)
            | Cell::Amount(_, _)
            | Cell::Text(_) => {}
            Cell::Range(a, b) => {
                stack.push(*a);
                stack.push(*b);
            }
            Cell::List(_) | Cell::Keyed(_, _) | Cell::Inst(_) => rigid = false,
            _ => panic!("BUG: a value id is a value cell"),
        }
    }
    rigid
}

/// A violation has a `present` source (`Outcome.HasPresent`).
pub fn has_present(heap: &Heap, violation: usize) -> bool {
    let sources = heap.sources_of(violation);
    let mut found = false;
    let mut i = 0;
    while !found && i < sources.len() {
        match &heap.cells[sources[i]] {
            Cell::Source(_, r) => found = matches!(r, Req::Present),
            _ => panic!("BUG: a source id is a source cell"),
        }
        i += 1;
    }
    found
}

/// The record of a canonical place: its outcomes, the elements of its lists
/// (`ElemFrom`): the thunks `elems` and the ready elements of the lists of the `Top` places
/// `families` (ids of the `PlaceTable`), the places it may read (`MayRead'`, ids of the
/// `PlaceTable`), and whether it reads places outside its region (the global reads of A.7).
pub struct Record {
    pub rep: Rep,
    pub elems: IdSet,
    pub families: IdSet,
    pub reads: IdSet,
    pub global: bool,
}

impl Record {
    /// No outcome, no element, no read.
    pub fn empty() -> Record {
        Record {
            rep: Rep::empty(),
            elems: IdSet::new(),
            families: IdSet::new(),
            reads: IdSet::new(),
            global: false,
        }
    }

    pub fn copy(&self) -> Record {
        Record {
            rep: self.rep.copy(),
            elems: self.elems.copy(),
            families: self.families.copy(),
            reads: self.reads.copy(),
            global: self.global,
        }
    }

    /// The join: the join of the reps, the unions of the sets, either global.
    pub fn join(a: &Record, b: &Record) -> Record {
        Record {
            rep: Rep::join(&a.rep, &b.rep),
            elems: IdSet::union(&a.elems, &b.elems),
            families: IdSet::union(&a.families, &b.families),
            reads: IdSet::union(&a.reads, &b.reads),
            global: a.global || b.global,
        }
    }

    pub fn same(a: &Record, b: &Record) -> bool {
        Rep::same(&a.rep, &b.rep)
            && IdSet::same(&a.elems, &b.elems)
            && IdSet::same(&a.families, &b.families)
            && IdSet::same(&a.reads, &b.reads)
            && a.global == b.global
    }
}

impl Default for Record {
    fn default() -> Record {
        Record::empty()
    }
}

/// The records of places: the places in the order they were added, the record of each, and an
/// index from a place `(frame, expr, 0)` to its id.
pub struct PlaceTable {
    pub places: Vec<Place>,
    pub records: Vec<Record>,
    pub index: KeyTable,
}

impl PlaceTable {
    pub fn new() -> PlaceTable {
        PlaceTable {
            places: Vec::new(),
            records: Vec::new(),
            index: KeyTable::new(),
        }
    }

    /// The id of a place in the table.
    pub fn id_of(&self, place: Place) -> Option<usize> {
        self.index.get((place.frame, place.expr, 0))
    }

    /// The id of a place, which is added with the empty record when the table lacks it.
    pub fn add(&mut self, place: Place) -> usize {
        match self.id_of(place) {
            Some(id) => id,
            None => {
                let id = self.places.len();
                self.index.insert((place.frame, place.expr, 0), id);
                self.places.push(place);
                self.records.push(Record::empty());
                id
            }
        }
    }

    pub fn len(&self) -> usize {
        self.places.len()
    }

    pub fn is_empty(&self) -> bool {
        self.places.is_empty()
    }

    /// The place of an id.
    pub fn place(&self, id: usize) -> Place {
        self.places[id]
    }

    /// The record of an id.
    pub fn record(&self, id: usize) -> &Record {
        &self.records[id]
    }

    /// Replace the record of an id.
    pub fn set(&mut self, id: usize, record: Record) {
        self.records[id] = record;
    }
}

impl Default for PlaceTable {
    fn default() -> PlaceTable {
        PlaceTable::new()
    }
}

/// The least depth of the value, thunk, instance and frame cells that the query asks about and of
/// the cells they reach: the least `n` with `Value.DepthLE n`, `Thunk.DepthLE n`,
/// `Instance.DepthLE n`, `Frame.DepthLE n` (`DepthLE` is monotone in `n`, so `DepthLE n x` exactly
/// when the depth of `x` is at most `n`). An entry is made when a depth is asked for, and kept; a
/// cell that is never asked about, such as a cell of a path, has none.
pub struct DepthTable {
    pub depths: Vec<Option<usize>>,
}

/// A cell on the stack of `DepthTable::depth` and the position of its next part.
#[derive(Clone, Copy)]
pub struct Visit {
    pub cell: usize,
    pub next: usize,
}

impl DepthTable {
    pub fn new() -> DepthTable {
        DepthTable { depths: Vec::new() }
    }

    /// The depth of a cell that has one, made before.
    fn known(&self, id: usize) -> usize {
        match self.depths[id] {
            Some(d) => d,
            None => panic!("BUG: a value, thunk, instance or frame holds only cells with a depth"),
        }
    }

    /// The depth of the cell `id` from the depths of its parts, which are made: the greatest of
    /// them (0 for none), one more for a pending thunk.
    fn depth_of(&self, heap: &Heap, id: usize) -> usize {
        let mut m = 0;
        let mut k = 0;
        let mut more = true;
        while more {
            match part(heap, id, k) {
                Some(p) => {
                    m = max(m, self.known(p));
                    k += 1;
                }
                None => more = false,
            }
        }
        match &heap.cells[id] {
            Cell::Pending(_, _) => m + 1,
            _ => m,
        }
    }

    /// An entry, none made, for each of the first `n` cells that the table has none for.
    fn grow(&mut self, n: usize) {
        while self.depths.len() < n {
            self.depths.push(None);
        }
    }

    /// The depth of a value, thunk, instance or frame cell. The depths of the cells it reaches
    /// that the table lacks are made first, the parts of a cell before the cell, with a stack: a
    /// cell holds only ids of earlier cells, so the ids on the stack fall from the bottom to the
    /// top, and the stack holds each id once. The depths made stay in the table.
    pub fn depth(&mut self, heap: &Heap, id: usize) -> usize {
        self.grow(heap.cells.len());
        if self.depths[id].is_none() {
            let mut stack = Vec::new();
            stack.push(Visit { cell: id, next: 0 });
            let mut top = 1;
            while top > 0 {
                let v = stack[top - 1];
                match part(heap, v.cell, v.next) {
                    Some(p) => {
                        stack[top - 1] = Visit {
                            cell: v.cell,
                            next: v.next + 1,
                        };
                        if self.depths[p].is_none() {
                            let w = Visit { cell: p, next: 0 };
                            if top < stack.len() {
                                stack[top] = w;
                            } else {
                                stack.push(w);
                            }
                            top += 1;
                        }
                    }
                    None => {
                        let d = self.depth_of(heap, v.cell);
                        self.depths[v.cell] = Some(d);
                        top -= 1;
                    }
                }
            }
        }
        self.known(id)
    }

    /// The least depth of an outcome (`Outcome.DepthLE`): a violation 0, a value its depth.
    pub fn outcome_depth(&mut self, heap: &Heap, o: Outcome) -> usize {
        match o {
            Outcome::Val(v) => self.depth(heap, v),
            Outcome::Violation(_) => 0,
        }
    }

    /// `Outcome.DepthLE limit o`.
    pub fn within(&mut self, heap: &Heap, o: Outcome, limit: usize) -> bool {
        self.outcome_depth(heap, o) <= limit
    }
}

/// The `k`th of the cells whose depths make the depth of a value, thunk, instance or frame cell,
/// none past the last: the ends of a range; the elements of a list; the values of a table (for
/// each row an `Inst` cell of its instance, then the parts of its key); the instance of an
/// instance value; the value of a ready thunk and the frame of a pending one; the thunks of the
/// arguments of an instance; the instance of a frame, its rest and the thunk of its binder at a
/// known position.
fn part(heap: &Heap, id: usize, k: usize) -> Option<usize> {
    match &heap.cells[id] {
        Cell::PathEnd
        | Cell::PathPush(_, _)
        | Cell::Subject(_, _, _)
        | Cell::Source(_, _)
        | Cell::Violation(_) => {
            panic!("BUG: only a value, a thunk, an instance or a frame has a depth")
        }
        Cell::Bool(_)
        | Cell::Num(_)
        | Cell::Radical(_, _)
        | Cell::Pair(_, _)
        | Cell::Amount(_, _)
        | Cell::Text(_) => None,
        Cell::Range(a, b) => {
            if k == 0 {
                Some(*a)
            } else if k == 1 {
                Some(*b)
            } else {
                None
            }
        }
        Cell::List(s) => nth(heap.ids_of(*s), k),
        Cell::Keyed(_, vs) => nth(heap.ids_of(*vs), k),
        Cell::Inst(i) => only(*i, k),
        Cell::Ready(v) => only(*v, k),
        Cell::Pending(_, f) => only(*f, k),
        Cell::Instance(_, _, s) => {
            let args = heap.args_of(*s);
            if k < args.len() {
                Some(args[k].thunk)
            } else {
                None
            }
        }
        Cell::FrameRoot(i, _) => only(*i, k),
        Cell::Frame(i, _, b, rest) => {
            if k == 0 {
                Some(*i)
            } else if k == 1 {
                Some(*rest)
            } else if k == 2 && b.position != 0 {
                Some(b.thunk)
            } else {
                None
            }
        }
    }
}

/// The `k`th id, none past the last.
fn nth(ids: &[usize], k: usize) -> Option<usize> {
    if k < ids.len() {
        Some(ids[k])
    } else {
        None
    }
}

/// The one part `x` at the position 0, none past it.
fn only(x: usize, k: usize) -> Option<usize> {
    if k == 0 {
        Some(x)
    } else {
        None
    }
}

impl Default for DepthTable {
    fn default() -> DepthTable {
        DepthTable::new()
    }
}

fn max(a: usize, b: usize) -> usize {
    if a < b {
        b
    } else {
        a
    }
}

#[cfg(test)]
mod tests {
    use super::{has_present, is_rigid, DepthTable, IdSet, Parts, PlaceTable, Record, Rep};
    use crate::eval::cells::{
        frame_extend, make_frame, make_instance, thunk_pending, thunk_ready, value_bool,
        value_inst, value_list, value_num,
    };
    use crate::eval::heap::{Arg, Draft, Heap, ReqDraft, Row};
    use crate::eval::outcome::{Outcome, Place};
    use crate::math::rationals::from_i64;

    fn num(heap: &mut Heap, n: i64) -> usize {
        value_num(heap, from_i64(n))
    }

    /// A violation with one source of a requirement.
    fn violation(heap: &mut Heap, present: bool) -> usize {
        let subject = heap.intern(Draft::Subject(0, None, &[]));
        let req = if present {
            ReqDraft::Present
        } else {
            ReqDraft::DivisorNotZero
        };
        let source = heap.intern(Draft::Source(subject, req));
        heap.intern(Draft::Violation(&[source]))
    }

    #[test]
    fn an_id_set_holds_each_id_once_in_the_order_added() {
        let mut s = IdSet::new();
        assert!(s.is_empty());
        assert!(s.insert(5));
        assert!(s.insert(2));
        assert!(!s.insert(5));
        assert!(s.insert(9));
        assert_eq!(s.items, vec![5, 2, 9]);
        assert_eq!(s.len(), 3);
        assert!(s.contains(2));
        assert!(!s.contains(3));
        let c = s.copy();
        assert_eq!(c.items, vec![5, 2, 9]);
        let mut t = IdSet::new();
        t.insert(9);
        t.insert(1);
        let u = IdSet::union(&s, &t);
        assert_eq!(u.items, vec![5, 2, 9, 1]);
        let v = IdSet::union(&t, &s);
        assert!(IdSet::same(&u, &v));
        assert!(!IdSet::same(&s, &t));
        let mut w = t.copy();
        assert!(w.insert_all(&s));
        assert!(!w.insert_all(&s));
        assert!(IdSet::same(&w, &u));
    }

    #[test]
    fn rigid_values_are_scalars_and_ranges_of_them() {
        let mut heap = Heap::new();
        let a = num(&mut heap, 1);
        let b = value_bool(&mut heap, true);
        let r = heap.intern(Draft::Range(a, a));
        let l = value_list(&mut heap, Vec::new());
        let bad = heap.intern(Draft::Range(a, l));
        let nested = heap.intern(Draft::Range(r, a));
        assert!(is_rigid(&heap, a));
        assert!(is_rigid(&heap, b));
        assert!(is_rigid(&heap, r));
        assert!(is_rigid(&heap, nested));
        assert!(!is_rigid(&heap, l));
        assert!(!is_rigid(&heap, bad));
    }

    #[test]
    fn a_present_source_is_found() {
        let mut heap = Heap::new();
        let p = violation(&mut heap, true);
        let f = violation(&mut heap, false);
        assert!(has_present(&heap, p));
        assert!(!has_present(&heap, f));
    }

    /// Reps of every kind, for the laws.
    fn samples(heap: &mut Heap) -> Vec<Rep> {
        let one = num(heap, 1);
        let two = num(heap, 2);
        let l1 = value_list(heap, Vec::new());
        let t = thunk_ready(heap, one);
        let l2 = value_list(heap, vec![t]);
        let i = make_instance(heap, 0, 0, Vec::new());
        let iv = value_inst(heap, i);
        let open = heap.intern(Draft::Range(one, l1));
        let present = violation(heap, true);
        let fin = violation(heap, false);
        let outcomes = [
            Outcome::Val(one),
            Outcome::Val(two),
            Outcome::Val(l1),
            Outcome::Val(l2),
            Outcome::Val(iv),
            Outcome::Val(open),
            Outcome::Violation(present),
            Outcome::Violation(fin),
        ];
        let mut reps = vec![Rep::empty()];
        let mut k = 0;
        while k < outcomes.len() {
            reps.push(Rep::of_outcome(heap, outcomes[k]));
            k += 1;
        }
        let a = Rep::join(&reps[3], &reps[5]);
        reps.push(a);
        let b = Rep::join(&reps[4], &reps[8]);
        reps.push(b);
        let c = Rep::join(&reps[7], &reps[6]);
        reps.push(c);
        reps
    }

    #[test]
    fn one_outcome_is_classified() {
        let mut heap = Heap::new();
        let reps = samples(&mut heap);
        assert!(reps[0].is_empty());
        assert!(matches!(reps[1], Rep::Single(_)));
        assert!(matches!(&reps[3], Rep::Plain(false, p) if p.lists.len() == 1));
        assert!(matches!(&reps[5], Rep::Plain(false, p) if p.insts.len() == 1));
        assert!(matches!(&reps[6], Rep::Plain(false, p) if p.other.len() == 1));
        assert!(reps[7].is_top());
        assert!(matches!(&reps[8], Rep::Plain(true, p) if p.is_empty()));
    }

    #[test]
    fn the_join_is_a_semilattice_with_the_empty_rep_as_unit() {
        let mut heap = Heap::new();
        let reps = samples(&mut heap);
        let mut i = 0;
        while i < reps.len() {
            let aa = Rep::join(&reps[i], &reps[i]);
            assert!(Rep::same(&aa, &reps[i]));
            let ae = Rep::join(&reps[i], &reps[0]);
            assert!(Rep::same(&ae, &reps[i]));
            let mut j = 0;
            while j < reps.len() {
                let ab = Rep::join(&reps[i], &reps[j]);
                let ba = Rep::join(&reps[j], &reps[i]);
                assert!(Rep::same(&ab, &ba));
                assert_eq!(Rep::same(&reps[i], &reps[j]), i == j);
                let mut k = 0;
                while k < reps.len() {
                    let bc = Rep::join(&reps[j], &reps[k]);
                    let left = Rep::join(&ab, &reps[k]);
                    let right = Rep::join(&reps[i], &bc);
                    assert!(Rep::same(&left, &right));
                    k += 1;
                }
                j += 1;
            }
            i += 1;
        }
    }

    #[test]
    fn the_join_closes_under_free_and_split() {
        let mut heap = Heap::new();
        let reps = samples(&mut heap);
        // two rigid values are apart
        let a = Rep::join(&reps[1], &reps[2]);
        assert!(matches!(&a, Rep::Top(p) if p.is_empty()));
        // a rigid value and a list are apart: a `Top` set stores no list (its family)
        let b = Rep::join(&reps[1], &reps[3]);
        assert!(matches!(&b, Rep::Top(p) if p.is_empty()));
        // two lists without a rigid value stay two lists
        let two = Rep::join(&reps[3], &reps[4]);
        assert!(matches!(&two, Rep::Plain(false, p) if p.lists.len() == 2));
        // a present violation drops the lists and keeps the instance
        let top = Rep::join(&two, &Rep::join(&reps[5], &reps[7]));
        assert!(matches!(&top, Rep::Top(p) if p.lists.is_empty() && p.insts.len() == 1));
        // a rigid value and a final violation are apart
        let c = Rep::join(&reps[1], &reps[8]);
        assert!(c.is_top());
        // a present violation absorbs a rigid value and keeps an instance
        let d = Rep::join(&reps[7], &reps[5]);
        assert!(matches!(&d, Rep::Top(p) if p.insts.len() == 1));
        let e = Rep::join(&d, &reps[1]);
        assert!(Rep::same(&d, &e));
        // without rigid values nothing is closed
        let f = Rep::join(&reps[8], &reps[5]);
        assert!(matches!(&f, Rep::Plain(true, p) if p.insts.len() == 1));
        // one rigid value with nothing else stays one
        let g = Rep::add(
            &heap,
            &reps[1],
            Outcome::Val(match reps[1] {
                Rep::Single(r) => r,
                _ => panic!("BUG: the sample is a single value"),
            }),
        );
        assert!(Rep::same(&g, &reps[1]));
        let h = Rep::join(&reps[0], &reps[1]);
        assert!(Rep::same(&h, &reps[1]));
    }

    #[test]
    fn parts_and_reps_copy_to_the_same() {
        let mut heap = Heap::new();
        let reps = samples(&mut heap);
        let mut i = 0;
        while i < reps.len() {
            assert!(Rep::same(&reps[i].copy(), &reps[i]));
            i += 1;
        }
        let p = Parts::empty();
        assert!(p.is_empty());
        assert!(Parts::same(&p.copy(), &p));
    }

    #[test]
    fn records_join_and_compare() {
        let mut heap = Heap::new();
        let reps = samples(&mut heap);
        let mut a = Record::empty();
        a.rep = reps[1].copy();
        a.elems.insert(4);
        a.reads.insert(0);
        let mut b = Record::empty();
        b.rep = reps[8].copy();
        b.reads.insert(1);
        b.families.insert(6);
        b.global = true;
        let ab = Record::join(&a, &b);
        let ba = Record::join(&b, &a);
        assert!(Record::same(&ab, &ba));
        assert!(ab.rep.is_top());
        assert!(ab.global);
        assert_eq!(ab.reads.len(), 2);
        assert!(ab.families.contains(6));
        assert!(Record::same(&ab.copy(), &ab));
        assert!(!Record::same(&a, &b));
        let e = Record::join(&a, &Record::empty());
        assert!(Record::same(&e, &a));
    }

    #[test]
    fn a_place_has_one_id_and_its_record() {
        let mut t = PlaceTable::new();
        assert!(t.is_empty());
        let p = Place { frame: 3, expr: 7 };
        let q = Place { frame: 7, expr: 3 };
        assert_eq!(t.id_of(p), None);
        let a = t.add(p);
        let b = t.add(q);
        assert_eq!(t.add(p), a);
        assert_ne!(a, b);
        assert_eq!(t.id_of(q), Some(b));
        assert_eq!(t.len(), 2);
        assert_eq!(t.place(b).frame, 7);
        assert!(t.record(a).rep.is_empty());
        let mut r = Record::empty();
        r.global = true;
        t.set(a, r);
        assert!(t.record(a).global);
        assert!(!t.record(b).global);
    }

    #[test]
    fn depths_follow_depth_le() {
        let mut heap = Heap::new();
        let mut depths = DepthTable::new();
        let one = num(&mut heap, 1);
        let ready = thunk_ready(&mut heap, one);
        let i0 = make_instance(&mut heap, 0, 0, Vec::new());
        let f0 = make_frame(&mut heap, i0, Some(1));
        let p1 = thunk_pending(&mut heap, 5, f0);
        let i1 = make_instance(
            &mut heap,
            0,
            0,
            vec![Arg {
                label: 1,
                thunk: p1,
            }],
        );
        let f1 = make_frame(&mut heap, i1, Some(1));
        let p2 = thunk_pending(&mut heap, 5, f1);
        let l = value_list(&mut heap, vec![ready, p2]);
        let iv = value_inst(&mut heap, i1);
        // a binder at a known position counts, at the position 0 it does not
        let g = frame_extend(&mut heap, f0, 9, p2, 1);
        let g0 = frame_extend(&mut heap, f0, 9, p2, 0);
        let p3 = thunk_pending(&mut heap, 5, g);
        let p30 = thunk_pending(&mut heap, 5, g0);
        let fin = violation(&mut heap, false);
        let row = Row {
            instance: i1,
            key_start: 1,
            key_len: 1,
        };
        // the values of a table: the instance of the row, then its key
        let keyed = heap.intern(Draft::Keyed(&[row], &[iv, one]));
        let keyed_list = heap.intern(Draft::Keyed(&[row], &[iv, l]));
        // the instance and the key parts of the rows count
        assert_eq!(depths.depth(&heap, keyed), 1);
        assert_eq!(depths.depth(&heap, keyed_list), 2);
        assert_eq!(depths.depth(&heap, one), 0);
        assert_eq!(depths.depth(&heap, ready), 0);
        assert_eq!(depths.depth(&heap, f0), 0);
        assert_eq!(depths.depth(&heap, p1), 1);
        assert_eq!(depths.depth(&heap, i1), 1);
        assert_eq!(depths.depth(&heap, p2), 2);
        assert_eq!(depths.depth(&heap, l), 2);
        assert_eq!(depths.depth(&heap, iv), 1);
        assert_eq!(depths.depth(&heap, g), 2);
        assert_eq!(depths.depth(&heap, g0), 0);
        assert_eq!(depths.depth(&heap, p3), 3);
        assert_eq!(depths.depth(&heap, p30), 1);
        assert_eq!(depths.outcome_depth(&heap, Outcome::Violation(fin)), 0);
        assert!(depths.within(&heap, Outcome::Val(l), 2));
        assert!(!depths.within(&heap, Outcome::Val(l), 1));
        // cells added later get their depths when they are asked for
        let r = heap.intern(Draft::Range(one, one));
        assert_eq!(depths.depth(&heap, r), 0);
    }

    #[test]
    fn a_depth_is_made_only_for_the_cells_asked_about() {
        // the heap may hold a cell that stands for nothing, such as a range whose ends are the
        // empty path; a depth asked about cells that do not reach it is made without it
        let mut heap = Heap::new();
        let nothing = heap.intern(Draft::Range(0, 0));
        let one = num(&mut heap, 1);
        let t = thunk_ready(&mut heap, one);
        let l = value_list(&mut heap, vec![t, t]);
        let mut depths = DepthTable::new();
        assert!(depths.within(&heap, Outcome::Val(l), 0));
        assert_eq!(depths.depths[nothing], None);
        assert_eq!(depths.depths[0], None);
        assert_eq!(depths.depths[l], Some(0));
        assert_eq!(depths.depths[t], Some(0));
        assert_eq!(depths.depths[one], Some(0));
    }

    #[test]
    #[should_panic(expected = "BUG: only a value, a thunk, an instance or a frame has a depth")]
    fn a_reached_cell_that_stands_for_nothing_is_a_bug() {
        let mut heap = Heap::new();
        let nothing = heap.intern(Draft::Range(0, 0));
        let mut depths = DepthTable::new();
        depths.depth(&heap, nothing);
    }
}
