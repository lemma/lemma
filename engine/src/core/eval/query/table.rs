//! The tables of the query: sets of ids, the record of a place with its `Rep`
//! and the join of two of them, and the table of the records of places. No `std` `HashMap`: every index is a `KeyTable`,
//! and every set keeps the order its ids were added in.

use crate::eval::context::Ctx;
use crate::eval::heap::{Cell, Heap};
use crate::eval::machine;
use crate::eval::outcome::{Memo, Outcome, Place};
use crate::eval::outcomes::veto_status;
use crate::eval::storage::{self, Stop};
use crate::eval::table::{IndexBuffer, KeyTable};
use crate::plan::occurrences::Direct;
use crate::plan::types::copied;
use crate::plan::typing::Slot;

/// Why a rule of the query does not go on: it needs the place first, or the run stops.
#[derive(Clone, Copy)]
pub enum Halt {
    Need(Place),
    Stop(Stop),
}

/// `storage::room`, for a rule of the query.
pub fn room(items: usize) -> Result<(), Halt> {
    match storage::room(items) {
        Ok(()) => Ok(()),
        Err(s) => Err(Halt::Stop(s)),
    }
}

/// `storage::step_room`, for a rule of the query.
pub fn step_room(items: usize) -> Result<(), Halt> {
    match storage::step_room(items) {
        Ok(()) => Ok(()),
        Err(s) => Err(Halt::Stop(s)),
    }
}

/// `machine::rule_room`, for a rule of the query.
pub fn rule_room(ctx: Ctx, heap: &Heap, memo: &Memo, place: Place) -> Result<(), Halt> {
    match machine::rule_room(ctx, heap, memo, place) {
        Ok(()) => Ok(()),
        Err(s) => Err(Halt::Stop(s)),
    }
}

// A newly allocated key table holds eight entries before its first resize.
const DIRECT_IDS: usize = 8;

/// Ids in first encounter order. Small sets use the ordered buffer directly.
/// Larger sets also index each id by its position.
pub struct IdSet {
    pub items: Vec<usize>,
    pub index: KeyTable,
}

impl IdSet {
    pub fn new() -> IdSet {
        copied(Self::try_new(&mut Direct))
    }

    pub(super) fn try_new<M: IndexBuffer>(host: &mut M) -> Result<Self, Stop> {
        Self::try_sized(0, host)
    }

    fn try_sized<M: IndexBuffer>(count: usize, host: &mut M) -> Result<Self, Stop> {
        Ok(IdSet {
            items: host.fresh(count)?,
            index: KeyTable {
                entries: Vec::new(),
                slots: Vec::new(),
            },
        })
    }

    pub fn contains(&self, id: usize) -> bool {
        if self.items.len() <= DIRECT_IDS {
            crate::plan::types::contains(&self.items, id)
        } else {
            self.index.get((id, 0, 0)).is_some()
        }
    }

    fn promote<M: IndexBuffer>(items: &[usize], host: &mut M) -> Result<KeyTable, Stop> {
        let mut index = host.index()?;
        let mut i = 0;
        while i < items.len() {
            host.remember(&mut index, (items[i], 0, 0), i)?;
            i += 1;
        }
        Ok(index)
    }

    /// Add an id. Whether the set did not hold it.
    pub fn insert(&mut self, id: usize) -> bool {
        copied(self.try_insert(id, &mut Direct))
    }

    /// Discard the unfinished set on refusal. The index may already hold the id.
    pub(super) fn try_insert<M: IndexBuffer>(
        &mut self,
        id: usize,
        host: &mut M,
    ) -> Result<bool, Stop> {
        if self.items.len() <= DIRECT_IDS {
            if self.contains(id) {
                return Ok(false);
            }
            if self.items.len() < DIRECT_IDS {
                host.store(&mut self.items, id)?;
                return Ok(true);
            }
            self.index = Self::promote(&self.items, host)?;
        }
        let added = host.remember(&mut self.index, (id, 0, 0), self.items.len())?;
        if added {
            host.store(&mut self.items, id)?;
        }
        Ok(added)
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
        copied(self.try_insert_all(other, &mut Direct))
    }

    pub(super) fn try_insert_all<M: IndexBuffer>(
        &mut self,
        other: &IdSet,
        host: &mut M,
    ) -> Result<bool, Stop> {
        let mut added = false;
        let mut i = 0;
        loop {
            if i >= other.items.len() {
                return Ok(added);
            }
            if self.try_insert(other.items[i], host)? {
                added = true;
            }
            i += 1;
        }
    }

    /// A set with the same ids in the same order.
    pub fn copy(&self) -> IdSet {
        copied(self.try_copy(&mut Direct))
    }

    pub(super) fn try_copy<M: IndexBuffer>(&self, host: &mut M) -> Result<Self, Stop> {
        let mut s = Self::try_sized(self.items.len(), host)?;
        s.try_insert_all(self, host)?;
        Ok(s)
    }

    /// The union: the ids of `a` in their order, then those of `b` that `a` lacks.
    pub fn union(a: &IdSet, b: &IdSet) -> IdSet {
        copied(Self::try_union(a, b, &mut Direct))
    }

    pub(super) fn try_union<M: IndexBuffer>(
        a: &IdSet,
        b: &IdSet,
        host: &mut M,
    ) -> Result<Self, Stop> {
        let mut s = a.try_copy(host)?;
        s.try_insert_all(b, host)?;
        Ok(s)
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
        copied(Self::try_empty(&mut Direct))
    }

    pub(super) fn try_empty<M: IndexBuffer>(host: &mut M) -> Result<Self, Stop> {
        Ok(Parts {
            lists: IdSet::try_new(host)?,
            insts: IdSet::try_new(host)?,
            other: IdSet::try_new(host)?,
        })
    }

    pub fn is_empty(&self) -> bool {
        self.lists.is_empty() && self.insts.is_empty() && self.other.is_empty()
    }

    pub fn copy(&self) -> Parts {
        copied(self.try_copy(&mut Direct))
    }

    fn try_copy<M: IndexBuffer>(&self, host: &mut M) -> Result<Self, Stop> {
        Ok(Parts {
            lists: self.lists.try_copy(host)?,
            insts: self.insts.try_copy(host)?,
            other: self.other.try_copy(host)?,
        })
    }

    /// Lists do not survive a join at Top. Only the instance and other
    /// value sets need to be merged in that case.
    fn join<M: IndexBuffer>(a: &Parts, b: &Parts, top: bool, host: &mut M) -> Result<Parts, Stop> {
        let lists = if top {
            IdSet::try_new(host)?
        } else {
            IdSet::try_union(&a.lists, &b.lists, host)?
        };
        Ok(Parts {
            lists,
            insts: IdSet::try_union(&a.insts, &b.insts, host)?,
            other: IdSet::try_union(&a.other, &b.other, host)?,
        })
    }

    fn at_top<M: IndexBuffer>(p: &Parts, host: &mut M) -> Result<Parts, Stop> {
        Ok(Parts {
            lists: IdSet::try_new(host)?,
            insts: p.insts.try_copy(host)?,
            other: p.other.try_copy(host)?,
        })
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
    /// Instance IDs in encounter order, including those retained by a top outcome.
    pub(super) fn instances(&self) -> &[usize] {
        match self {
            Rep::Single(_) => &[],
            Rep::Top(parts) | Rep::Plain(_, parts) => &parts.insts.items,
        }
    }

    /// List and table IDs in encounter order. A top outcome uses its family.
    pub(super) fn lists(&self) -> &[usize] {
        match self {
            Rep::Plain(_, p) => &p.lists.items,
            _ => &[],
        }
    }

    /// No outcome.
    pub fn empty() -> Rep {
        copied(Self::try_empty(&mut Direct))
    }

    fn try_empty<M: IndexBuffer>(host: &mut M) -> Result<Self, Stop> {
        Ok(Rep::Plain(false, Parts::try_empty(host)?))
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
        copied(self.try_copy(&mut Direct))
    }

    pub(super) fn try_copy<M: IndexBuffer>(&self, host: &mut M) -> Result<Self, Stop> {
        match self {
            Rep::Top(p) => Ok(Rep::Top(p.try_copy(host)?)),
            Rep::Single(r) => Ok(Rep::Single(*r)),
            Rep::Plain(f, p) => Ok(Rep::Plain(*f, p.try_copy(host)?)),
        }
    }

    /// `⊔`: the union of two closed sets of outcomes, closed again. A `Top` side gives `Top`
    /// (`free`); two different rigid values are apart, and so are a rigid value and any outcome
    /// that is not it (`split`), which give `Top`; two sets with no rigid value stay without one.
    pub fn join(a: &Rep, b: &Rep) -> Rep {
        copied(Self::try_join(a, b, &mut Direct))
    }

    pub(super) fn try_join<M: IndexBuffer>(a: &Rep, b: &Rep, host: &mut M) -> Result<Rep, Stop> {
        Ok(match (a, b) {
            (Rep::Top(p), Rep::Top(q)) => Rep::Top(Parts::join(p, q, true, host)?),
            (Rep::Top(p), Rep::Single(_)) => Rep::Top(Parts::at_top(p, host)?),
            (Rep::Single(_), Rep::Top(q)) => Rep::Top(Parts::at_top(q, host)?),
            (Rep::Top(p), Rep::Plain(_, q)) => Rep::Top(Parts::join(p, q, true, host)?),
            (Rep::Plain(_, p), Rep::Top(q)) => Rep::Top(Parts::join(p, q, true, host)?),
            (Rep::Single(r), Rep::Single(s)) => {
                if *r == *s {
                    Rep::Single(*r)
                } else {
                    Rep::Top(Parts::try_empty(host)?)
                }
            }
            (Rep::Single(r), Rep::Plain(f, q)) => {
                if !*f && q.is_empty() {
                    Rep::Single(*r)
                } else {
                    Rep::Top(Parts::at_top(q, host)?)
                }
            }
            (Rep::Plain(f, p), Rep::Single(s)) => {
                if !*f && p.is_empty() {
                    Rep::Single(*s)
                } else {
                    Rep::Top(Parts::at_top(p, host)?)
                }
            }
            (Rep::Plain(f, p), Rep::Plain(g, q)) => {
                Rep::Plain(*f || *g, Parts::join(p, q, false, host)?)
            }
        })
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
        copied(Self::try_of_outcome(heap, o, &mut Direct))
    }

    pub(super) fn try_of_outcome<M: IndexBuffer>(
        heap: &Heap,
        o: Outcome,
        host: &mut M,
    ) -> Result<Rep, Stop> {
        Ok(match o {
            Outcome::Violation(_) => match veto_status(heap, o) {
                None => Rep::Top(Parts::try_empty(host)?),
                Some(_) => Rep::Plain(true, Parts::try_empty(host)?),
            },
            Outcome::Val(v) => {
                if try_is_rigid(heap, v, host)? {
                    Rep::Single(v)
                } else {
                    let mut p = Parts::try_empty(host)?;
                    match &heap.cells[v] {
                        Cell::List(_) | Cell::Keyed(_, _) => {
                            p.lists.try_insert(v, host)?;
                        }
                        Cell::Inst(_) => {
                            p.insts.try_insert(v, host)?;
                        }
                        Cell::Range(_, _) => {
                            p.other.try_insert(v, host)?;
                        }
                        _ => panic!("BUG: an outcome value is a value cell"),
                    }
                    Rep::Plain(false, p)
                }
            }
        })
    }

    /// The rep with one more outcome.
    pub fn add(heap: &Heap, rep: &Rep, o: Outcome) -> Rep {
        copied(Self::try_add(heap, rep, o, &mut Direct))
    }

    pub(super) fn try_add<M: IndexBuffer>(
        heap: &Heap,
        rep: &Rep,
        o: Outcome,
        host: &mut M,
    ) -> Result<Rep, Stop> {
        let one = Self::try_of_outcome(heap, o, host)?;
        Self::try_join(rep, &one, host)
    }
}

impl Default for Rep {
    fn default() -> Rep {
        Rep::empty()
    }
}

/// A value is rigid (`Value.Rigid`): a value that a primitive reads (`view`, `operand_of`), or a
/// range of rigid values. The ends of ranges are read from a stack, without recursion.
fn try_is_rigid<M: IndexBuffer>(heap: &Heap, value: usize, host: &mut M) -> Result<bool, Stop> {
    let mut stack = Vec::new();
    host.store(&mut stack, value)?;
    let mut rigid = true;
    loop {
        if !rigid || stack.is_empty() {
            return Ok(rigid);
        }
        let n = stack.len();
        let v = stack[n - 1];
        stack.resize(n - 1, v);
        match &heap.cells[v] {
            Cell::Bool(_) | Cell::Num(_) | Cell::Amount(_, _) | Cell::Text(_) => {}
            Cell::Range(a, b) => {
                host.store(&mut stack, *a)?;
                host.store(&mut stack, *b)?;
            }
            Cell::List(_) | Cell::Keyed(_, _) | Cell::Inst(_) => rigid = false,
            _ => panic!("BUG: a value id is a value cell"),
        }
    }
}

/// The record of a place: its outcomes, the elements of its lists
/// (`ElemFrom`): the thunks `elems` and the ready elements of the lists of the `Top` places
/// `families` (ids of the `PlaceTable`), the places it may read (`MayRead'`, ids of the
/// `PlaceTable`; `ways` as well), and whether it has
/// global reads (`World::global_reads`).
pub struct Record {
    pub rep: Rep,
    pub elems: IdSet,
    pub families: IdSet,
    pub reads: IdSet,
    /// The reads along the paths of the units that a supplied value names, which the records of the
    /// rows on those paths share (ids of `Ways`).
    pub ways: IdSet,
    pub global: bool,
    /// In a widening table, a reference can borrow the elements and families
    /// of its sole read. Returned records always own both sets.
    pub shared: bool,
}

impl Record {
    /// No outcome, no element, no read.
    pub fn empty() -> Record {
        copied(Self::try_empty(&mut Direct))
    }

    pub(super) fn try_empty<M: IndexBuffer>(host: &mut M) -> Result<Self, Stop> {
        Ok(Record {
            rep: Rep::try_empty(host)?,
            elems: IdSet::try_new(host)?,
            families: IdSet::try_new(host)?,
            reads: IdSet::try_new(host)?,
            ways: IdSet::try_new(host)?,
            global: false,
            shared: false,
        })
    }

    pub fn copy(&self) -> Record {
        copied(self.try_copy(&mut Direct))
    }

    pub(super) fn try_copy<M: IndexBuffer>(&self, host: &mut M) -> Result<Self, Stop> {
        self.try_copy_from(self, host)
    }

    pub(super) fn try_copy_from<M: IndexBuffer>(
        &self,
        source: &Record,
        host: &mut M,
    ) -> Result<Self, Stop> {
        Ok(Record {
            rep: self.rep.try_copy(host)?,
            elems: source.elems.try_copy(host)?,
            families: source.families.try_copy(host)?,
            reads: self.reads.try_copy(host)?,
            ways: self.ways.try_copy(host)?,
            global: self.global,
            shared: false,
        })
    }

    /// The join: the join of the reps, the unions of the sets, either global.
    pub fn join(a: &Record, b: &Record) -> Record {
        copied(Self::try_join(a, b, &mut Direct))
    }

    pub(super) fn try_join<M: IndexBuffer>(
        a: &Record,
        b: &Record,
        host: &mut M,
    ) -> Result<Self, Stop> {
        Ok(Record {
            rep: Rep::try_join(&a.rep, &b.rep, host)?,
            elems: IdSet::try_union(&a.elems, &b.elems, host)?,
            families: IdSet::try_union(&a.families, &b.families, host)?,
            reads: IdSet::try_union(&a.reads, &b.reads, host)?,
            ways: IdSet::try_union(&a.ways, &b.ways, host)?,
            global: a.global || b.global,
            shared: false,
        })
    }

    /// Two records hold the same (tests).
    #[cfg(test)]
    pub fn same(a: &Record, b: &Record) -> bool {
        Rep::same(&a.rep, &b.rep)
            && IdSet::same(&a.elems, &b.elems)
            && IdSet::same(&a.families, &b.families)
            && IdSet::same(&a.reads, &b.reads)
            && IdSet::same(&a.ways, &b.ways)
            && a.global == b.global
            && a.shared == b.shared
    }

    /// A late read takes the same from the two records: the same outcomes and the same elements.
    pub fn same_late(a: &Record, b: &Record) -> bool {
        Rep::same(&a.rep, &b.rep) && IdSet::same(&a.elems, &b.elems)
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
        copied(Self::try_new(&mut Direct))
    }

    pub(super) fn try_new<M: IndexBuffer>(host: &mut M) -> Result<Self, Stop> {
        Ok(PlaceTable {
            places: Vec::new(),
            records: Vec::new(),
            index: host.index()?,
        })
    }

    /// The id of a place in the table.
    pub fn id_of(&self, place: Place) -> Option<usize> {
        self.index.get((place.frame, place.expr, 0))
    }

    /// The id of a place, which is added with the empty record when the table lacks it.
    pub fn add(&mut self, place: Place) -> usize {
        copied(self.try_add(place, &mut Direct))
    }

    /// Hits need no storage. A failed insertion ends the world that owns the table.
    pub(super) fn try_add<M: IndexBuffer + Slot<Place> + Slot<Record>>(
        &mut self,
        place: Place,
        host: &mut M,
    ) -> Result<usize, Stop> {
        match self.id_of(place) {
            Some(id) => Ok(id),
            None => {
                let id = self.places.len();
                host.remember(&mut self.index, (place.frame, place.expr, 0), id)?;
                host.store(&mut self.places, place)?;
                let record = Record::try_empty(host)?;
                host.store(&mut self.records, record)?;
                Ok(id)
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

#[cfg(test)]
mod tests {
    use super::{try_is_rigid, veto_status, Direct, IdSet, Parts, PlaceTable, Record, Rep};
    use crate::eval::cells::{
        make_instance, thunk_ready, value_bool, value_inst, value_list, value_num,
    };
    use crate::eval::heap::{Draft, Heap, ReqDraft};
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
    fn small_sets_promote_only_for_a_new_id_and_keep_first_encounter_order() {
        crate::eval::storage::Reservations::check_prefixes(|host| {
            let mut ids = IdSet::try_new(host)?;
            assert_eq!(host.sizes, [13]);
            let order = [19, 3, 5, 0, 7, 37, 1, usize::MAX];
            for id in order {
                assert!(ids.try_insert(id, host)?);
            }
            assert!(ids.index.slots.is_empty());
            let paid = host.sizes.len();
            for id in order {
                assert!(!ids.try_insert(id, host)?);
            }
            assert_eq!(host.sizes.len(), paid);
            assert!(ids.try_insert(23, host)?);
            assert_eq!(ids.index.entries.len(), 9);
            assert_eq!(ids.items, [19, 3, 5, 0, 7, 37, 1, usize::MAX, 23]);
            let copy = ids.try_copy(host)?;
            assert_eq!(copy.items, ids.items);
            for id in &copy.items {
                assert!(ids.contains(*id));
                assert!(copy.contains(*id));
            }
            assert!(!copy.contains(24));
            Ok(())
        });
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
        assert!(try_is_rigid(&heap, a, &mut Direct).unwrap());
        assert!(try_is_rigid(&heap, b, &mut Direct).unwrap());
        assert!(try_is_rigid(&heap, r, &mut Direct).unwrap());
        assert!(try_is_rigid(&heap, nested, &mut Direct).unwrap());
        assert!(!try_is_rigid(&heap, l, &mut Direct).unwrap());
        assert!(!try_is_rigid(&heap, bad, &mut Direct).unwrap());
    }

    #[test]
    fn a_present_source_is_found() {
        let mut heap = Heap::new();
        let p = violation(&mut heap, true);
        let f = violation(&mut heap, false);
        assert_eq!(veto_status(&heap, Outcome::Violation(p)), None);
        assert_eq!(veto_status(&heap, Outcome::Violation(f)), Some(true));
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
    fn joining_at_top_never_materializes_discarded_lists() {
        use crate::eval::storage::Reservations;

        let mut left = Parts::empty();
        let mut right = Parts::empty();
        left.insts.insert(12);
        right.insts.insert(7);
        right.insts.insert(12);
        left.other.insert(14);
        right.other.insert(6);
        let mut first = Reservations {
            sizes: vec![13],
            grants: usize::MAX,
        };
        Parts::join(&left, &right, true, &mut first).unwrap();
        for i in 0..64 {
            right.lists.insert(i);
        }
        let mut second = Reservations {
            sizes: vec![13],
            grants: usize::MAX,
        };
        let merged = Parts::join(&left, &right, true, &mut second).unwrap();
        assert_eq!(first.sizes, second.sizes);
        assert!(merged.lists.is_empty());
        assert_eq!(merged.insts.items, [12, 7]);
        assert_eq!(merged.other.items, [14, 6]);
        let mut heap = Heap::new();
        let reps = samples(&mut heap);
        for a in &reps {
            for b in &reps {
                let checked = Reservations::check_prefixes(|host| Rep::try_join(a, b, host));
                assert!(Rep::same(&checked, &Rep::join(a, b)));
            }
        }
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
            let copy =
                crate::eval::storage::Reservations::check_prefixes(|host| reps[i].try_copy(host));
            assert!(Rep::same(&copy, &reps[i]));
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
    fn checked_place_growth_keeps_ids_and_hits_do_not_allocate() {
        crate::eval::storage::Reservations::check_prefixes(|host| {
            let mut table = PlaceTable::try_new(host)?;
            for id in 0..33 {
                let p = Place {
                    frame: id % 3,
                    expr: id,
                };
                assert_eq!(table.try_add(p, host)?, id);
                assert!(table.record(id).rep.is_empty());
            }
            let count = host.sizes.len();
            for id in (0..33).rev() {
                let p = Place {
                    frame: id % 3,
                    expr: id,
                };
                assert_eq!(table.try_add(p, host)?, id);
            }
            assert_eq!(host.sizes.len(), count);
            Ok(())
        });
    }

    #[test]
    fn checked_record_merge_preserves_first_occurrences_and_independent_copies() {
        crate::eval::storage::Reservations::check_prefixes(|host| {
            let mut first = Record::try_empty(host)?;
            first.reads.try_insert(7, host)?;
            first.reads.try_insert(3, host)?;
            first.ways.try_insert(6, host)?;
            first.elems.try_insert(2, host)?;
            first.families.try_insert(4, host)?;
            let mut second = first.try_copy(host)?;
            assert!(Record::same(&first, &second));
            second.reads.try_insert(5, host)?;
            second.global = true;
            let joined = Record::try_join(&first, &second, host)?;
            assert_eq!(joined.reads.items, [7, 3, 5]);
            assert_eq!(first.reads.items, [7, 3]);
            assert_eq!(joined.ways.items, [6]);
            assert_eq!(joined.elems.items, [2]);
            assert_eq!(joined.families.items, [4]);
            assert!(joined.global);
            assert!(!first.global);
            Ok(())
        });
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
}
