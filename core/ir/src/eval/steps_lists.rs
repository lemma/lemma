//! The rules of the list operators (Lean `Step.append` to `Step.lookup`).

use crate::eval::cells::{
    element, frame_extend, instance_of_value, list_len, thunk_pending, value_inst, value_list,
};
use crate::eval::context::Ctx;
use crate::eval::copies::{one_place, two_ids};
use crate::eval::heap::{Cell, Heap, Requirement};
use crate::eval::keyed::{key_len, key_place, keyed_out, lookup_out};
use crate::eval::lists::{append_out, keep, product_out, sort_thunks, sum_out, top_out};
use crate::eval::outcome::{Memo, Outcome, Place, Stepped};
use crate::eval::outcomes::{is_bool, junction, raise, strict, Strict};
use crate::eval::reads::{element_place, force, gather, get, places_of, Forced, Gathered};
use crate::ir::program::Node;
use crate::ir::syntax::{Direction, Elem};

/// What the list operand of a rule gives: its place is needed, or it is no value (the rule passes
/// it on), or it is a list: the value and the number of its elements (the elements are taken one
/// at a time, with `element`).
enum ListRead {
    Need(Place),
    Pass(Place, Outcome),
    Elements(Place, usize, usize),
}

/// Read the list operand of a rule at its place.
fn list_operand(heap: &mut Heap, memo: &Memo, frame: usize, l: usize) -> ListRead {
    let p = Place { frame, expr: l };
    match get(memo, p) {
        None => ListRead::Need(p),
        Some(Outcome::Violation(v)) => ListRead::Pass(p, Outcome::Violation(v)),
        Some(Outcome::Val(v)) => match list_len(heap, v) {
            Some(n) => ListRead::Elements(p, v, n),
            None => panic!("BUG: no rule applies: the operand of a list operator is a list"),
        },
    }
}

/// The reads of a rule that reads one place.
fn one_read(p: Place) -> Vec<Place> {
    one_place(p)
}

/// The rule of a list operator. A rule that reads the elements of its list starts at the element
/// `cursor` (`step`).
pub fn step_list_operator(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    cursor: usize,
) -> Stepped {
    match &ctx.program.exprs.nodes[place.expr] {
        Node::Append(a, b) => step_append(heap, memo, place, *a, *b),
        Node::Map(l, body) => step_map(heap, memo, place, *l, *body),
        Node::Filter(l, cond) => {
            let body = Body { l: *l, expr: *cond };
            step_elementwise(ctx, heap, memo, place, body, Kind::Filter, cursor)
        }
        Node::Sort(l, key, dir) => {
            let desc = matches!(dir, Direction::Desc);
            let body = Body { l: *l, expr: *key };
            step_elementwise(ctx, heap, memo, place, body, Kind::Sort(desc), cursor)
        }
        Node::Sum(l, body, ty) => {
            let body = Body { l: *l, expr: *body };
            step_elementwise(ctx, heap, memo, place, body, Kind::Sum(ty), cursor)
        }
        Node::Product(l, body) => {
            let body = Body { l: *l, expr: *body };
            step_elementwise(ctx, heap, memo, place, body, Kind::Product, cursor)
        }
        Node::Find(l, cond) => step_find(ctx, heap, memo, place, *l, *cond, cursor),
        Node::Any(l, cond) => {
            let body = Body { l: *l, expr: *cond };
            step_quantifier(heap, memo, place, body, true, cursor)
        }
        Node::All(l, cond) => {
            let body = Body { l: *l, expr: *cond };
            step_quantifier(heap, memo, place, body, false, cursor)
        }
        Node::Top(l, n) => step_top(ctx, heap, memo, place, *l, *n),
        Node::First(l) => step_end(ctx, heap, memo, place, *l, true),
        Node::Last(l) => step_end(ctx, heap, memo, place, *l, false),
        Node::Unique(l) => step_keyed(ctx, heap, memo, place, *l, false, cursor),
        Node::Index(l) => step_keyed(ctx, heap, memo, place, *l, true, cursor),
        Node::Lookup(t, ks) => step_lookup(ctx, heap, memo, place, *t, ks),
        _ => panic!("BUG: no rule applies: the expression is of no form with a rule"),
    }
}

/// `append` (Lean `Step.append`).
fn step_append(heap: &mut Heap, memo: &Memo, place: Place, a: usize, b: usize) -> Stepped {
    let reads = places_of(place.frame, &two_ids(a, b));
    match gather(memo, &reads) {
        Gathered::Need(p) => Stepped::Need(p, 0),
        Gathered::Got(os) => match strict(heap, &os) {
            Strict::Violation(o) => Stepped::Done(reads, o),
            Strict::Values(vs) => {
                let out = append_out(heap, &vs);
                done_or_bug!(reads, out, "append of two lists")
            }
        },
    }
}

/// `map` and `mapNone`: the elements are thunks of the body in the frame of each element (Lean
/// `Step.map`).
fn step_map(heap: &mut Heap, memo: &Memo, place: Place, l: usize, body: usize) -> Stepped {
    match list_operand(heap, memo, place.frame, l) {
        ListRead::Need(p) => Stepped::Need(p, 0),
        ListRead::Pass(p, o) => Stepped::Done(one_read(p), o),
        ListRead::Elements(p, v, n) => {
            let mut thunks = Vec::new();
            let mut j = 0;
            while j < n {
                let t = element(heap, v, j);
                let f = frame_extend(heap, place.frame, place.expr, t, j + 1);
                thunks.push(thunk_pending(heap, body, f));
                j += 1;
            }
            Stepped::Done(one_read(p), Outcome::Val(value_list(heap, thunks)))
        }
    }
}

/// The rules that read the list and a body in the frame of each element, all of them.
#[derive(Clone, Copy)]
enum Kind<'a> {
    Filter,
    Sort(bool),
    Sum(&'a Elem),
    Product,
}

/// The list operand and the expression that a rule reads in the frame of each element.
#[derive(Clone, Copy)]
struct Body {
    l: usize,
    expr: usize,
}

/// The value of a list operand and the number of its elements.
#[derive(Clone, Copy)]
struct ListAt {
    v: usize,
    n: usize,
}

/// The first element, from the element `cursor` on, whose place at an expression has no outcome:
/// that place and the index of the element (the frame of an element is made when the read
/// reaches it).
fn first_missing(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    list: ListAt,
    expr: usize,
    cursor: usize,
) -> Option<(Place, usize)> {
    let mut k = cursor;
    while k < list.n {
        let t = element(heap, list.v, k);
        let q = element_place(heap, place.expr, place.frame, t, k + 1, expr);
        if get(memo, q).is_none() {
            return Some((q, k));
        }
        k += 1;
    }
    None
}

/// The first `n` elements of a list with the places of an expression in their frames and the
/// outcomes there, in order (Lean `elementPlaces`, `Gets`): every one of them has an outcome.
fn element_reads(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    v: usize,
    n: usize,
    expr: usize,
) -> (Vec<usize>, Vec<Place>, Vec<Outcome>) {
    let mut ts = Vec::new();
    let mut places = Vec::new();
    let mut os = Vec::new();
    let mut k = 0;
    while k < n {
        let t = element(heap, v, k);
        let q = element_place(heap, place.expr, place.frame, t, k + 1, expr);
        match get(memo, q) {
            None => panic!("BUG: an element that a rule reads in its last pass has no outcome"),
            Some(o) => os.push(o),
        }
        ts.push(t);
        places.push(q);
        k += 1;
    }
    (ts, places, os)
}

/// The number of elements of a list that a junction reads (Lean `Junction`): from the element
/// `cursor` on, up to and with the first outcome that is the absorbing boolean, or all of them;
/// or the first place that has no outcome and the index of its element.
fn junction_stop(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    list: ListAt,
    body: Body,
    absorbing: bool,
    cursor: usize,
) -> Result<usize, (Place, usize)> {
    let mut k = cursor;
    while k < list.n {
        let t = element(heap, list.v, k);
        let q = element_place(heap, place.expr, place.frame, t, k + 1, body.expr);
        match get(memo, q) {
            None => return Err((q, k)),
            Some(o) => {
                if is_bool(heap, absorbing, o) {
                    return Ok(k + 1);
                }
            }
        }
        k += 1;
    }
    Ok(list.n)
}

/// `filter`, `sort`, `sum` and `product` (Lean `Step.filter`, `sort`, `sum`, `product`).
fn step_elementwise(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    body: Body,
    kind: Kind,
    cursor: usize,
) -> Stepped {
    match list_operand(heap, memo, place.frame, body.l) {
        ListRead::Need(p) => Stepped::Need(p, 0),
        ListRead::Pass(p, o) => Stepped::Done(one_read(p), o),
        ListRead::Elements(p, v, n) => {
            if let Some((q, k)) =
                first_missing(heap, memo, place, ListAt { v, n }, body.expr, cursor)
            {
                return Stepped::Need(q, k);
            }
            let (ts, elements, os) = element_reads(heap, memo, place, v, n, body.expr);
            let mut reads = one_read(p);
            let mut i = 0;
            while i < elements.len() {
                reads.push(elements[i]);
                i += 1;
            }
            match strict(heap, &os) {
                Strict::Violation(o) => Stepped::Done(reads, o),
                Strict::Values(vs) => match kind {
                    Kind::Filter => {
                        let kept = keep(heap, &ts, &vs);
                        Stepped::Done(reads, Outcome::Val(value_list(heap, kept)))
                    }
                    Kind::Sort(desc) => {
                        let sorted = sort_thunks(heap, desc, &ts, &vs);
                        Stepped::Done(reads, Outcome::Val(value_list(heap, sorted)))
                    }
                    Kind::Sum(ty) => {
                        let out = sum_out(ctx, heap, place.frame, ty, &vs);
                        done_or_bug!(reads, out, "a sum has the zero of its type")
                    }
                    Kind::Product => {
                        let out = product_out(ctx, heap, place.frame, &vs);
                        done_or_bug!(reads, out, "a product of values")
                    }
                },
            }
        }
    }
}

/// Where `find` stops reading conditions: at the first true one, at the first that is no value
/// (with that outcome), or after all of them.
enum FindStop {
    Found(usize),
    NoValue(usize, Outcome),
    Nothing,
}

/// `find`: the conditions are read in order from the first element; the first true one gives the
/// element, and a list with none is the violation that nothing matches (Lean `Step.find`,
/// `Finds`). The conditions are looked at from the element `cursor` on; once the rule stops, the
/// places of all the conditions up to there are its reads.
fn step_find(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    l: usize,
    cond: usize,
    cursor: usize,
) -> Stepped {
    let (p, v, n) = match list_operand(heap, memo, place.frame, l) {
        ListRead::Need(p) => return Stepped::Need(p, 0),
        ListRead::Pass(p, o) => return Stepped::Done(one_read(p), o),
        ListRead::Elements(p, v, n) => (p, v, n),
    };
    let mut stop = FindStop::Nothing;
    let mut k = cursor;
    while matches!(stop, FindStop::Nothing) && k < n {
        let t = element(heap, v, k);
        let f = frame_extend(heap, place.frame, place.expr, t, k + 1);
        let c = Place {
            frame: f,
            expr: cond,
        };
        match get(memo, c) {
            None => return Stepped::Need(c, k),
            Some(o) => {
                if is_bool(heap, true, o) {
                    stop = FindStop::Found(k);
                } else if !is_bool(heap, false, o) {
                    stop = match o {
                        Outcome::Violation(_) => FindStop::NoValue(k, o),
                        Outcome::Val(_) => {
                            panic!("BUG: no rule applies: a condition of a find is a boolean")
                        }
                    };
                }
            }
        }
        k += 1;
    }
    match stop {
        FindStop::Found(k) => {
            let t = element(heap, v, k);
            match force(heap, memo, t) {
                Forced::Need(q) => Stepped::Need(q, k),
                Forced::Got(rt, ot) => {
                    let mut reads = find_reads(heap, place, p, v, k + 1, cond);
                    let mut j = 0;
                    while j < rt.len() {
                        reads.push(rt[j]);
                        j += 1;
                    }
                    Stepped::Done(reads, ot)
                }
            }
        }
        FindStop::NoValue(k, o) => Stepped::Done(find_reads(heap, place, p, v, k + 1, cond), o),
        FindStop::Nothing => {
            let reads = find_reads(heap, place, p, v, n, cond);
            let o = raise(ctx, heap, place.frame, Requirement::Match(Vec::new()));
            Stepped::Done(reads, o)
        }
    }
}

/// The reads of `find`: the list, then the places of the conditions of the first `n` elements.
fn find_reads(
    heap: &mut Heap,
    place: Place,
    p: Place,
    v: usize,
    n: usize,
    cond: usize,
) -> Vec<Place> {
    let mut reads = one_read(p);
    let mut k = 0;
    while k < n {
        let t = element(heap, v, k);
        let f = frame_extend(heap, place.frame, place.expr, t, k + 1);
        reads.push(Place {
            frame: f,
            expr: cond,
        });
        k += 1;
    }
    reads
}

/// `any` and `all`: the conditions are read in order up to the first that decides (Lean
/// `Step.any`, `Step.all`).
fn step_quantifier(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    body: Body,
    absorbing: bool,
    cursor: usize,
) -> Stepped {
    match list_operand(heap, memo, place.frame, body.l) {
        ListRead::Need(p) => Stepped::Need(p, 0),
        ListRead::Pass(p, o) => Stepped::Done(one_read(p), o),
        ListRead::Elements(p, v, n) => {
            let stop =
                match junction_stop(heap, memo, place, ListAt { v, n }, body, absorbing, cursor) {
                    Err((q, k)) => return Stepped::Need(q, k),
                    Ok(stop) => stop,
                };
            let (_, rs, os) = element_reads(heap, memo, place, v, stop, body.expr);
            let mut reads = one_read(p);
            let mut i = 0;
            while i < rs.len() {
                reads.push(rs[i]);
                i += 1;
            }
            Stepped::Done(reads, junction(heap, absorbing, &os))
        }
    }
}

/// `top` (Lean `Step.top`).
fn step_top(ctx: Ctx, heap: &mut Heap, memo: &Memo, place: Place, l: usize, n: usize) -> Stepped {
    let reads = places_of(place.frame, &two_ids(l, n));
    match gather(memo, &reads) {
        Gathered::Need(p) => Stepped::Need(p, 0),
        Gathered::Got(os) => match strict(heap, &os) {
            Strict::Violation(o) => Stepped::Done(reads, o),
            Strict::Values(vs) => {
                let out = top_out(ctx, heap, place.frame, &vs);
                done_or_bug!(reads, out, "top of a list and a number")
            }
        },
    }
}

/// `first` and `last` (Lean `Step.first`, `firstEmpty`, `last`, `lastEmpty`).
fn step_end(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    l: usize,
    first: bool,
) -> Stepped {
    match list_operand(heap, memo, place.frame, l) {
        ListRead::Need(p) => Stepped::Need(p, 0),
        ListRead::Pass(p, o) => Stepped::Done(one_read(p), o),
        ListRead::Elements(p, v, n) => {
            let mut reads = one_read(p);
            if n == 0 {
                let o = raise(ctx, heap, place.frame, Requirement::ListNotEmpty);
                Stepped::Done(reads, o)
            } else {
                let t = element(heap, v, if first { 0 } else { n - 1 });
                match force(heap, memo, t) {
                    Forced::Need(q) => Stepped::Need(q, 0),
                    Forced::Got(rt, o) => {
                        let mut j = 0;
                        while j < rt.len() {
                            reads.push(rt[j]);
                            j += 1;
                        }
                        Stepped::Done(reads, o)
                    }
                }
            }
        }
    }
}

/// What `unique` and `index` read of an element: the value of an instance and the outcomes of the
/// members of its key, an instance of a table, whose value is made when all is read, with the
/// outcomes of the members of its key, or an outcome that is no value (Lean `Keys`).
enum Item {
    Listed(usize, Vec<Outcome>),
    Row(usize, Vec<Outcome>),
    NoValue(Outcome),
}

/// The outcomes of the members of the key of an instance, in order, or the first place that has
/// none: the places are read as far as they are made, one at a time.
enum KeyRead {
    Need(Place),
    Got(Vec<Place>, Vec<Outcome>),
}

/// Read the key of an instance (Lean `Keys`, `keyPlaces`, `Gets`).
fn key_read(ctx: Ctx, heap: &mut Heap, memo: &Memo, instance: usize) -> KeyRead {
    let n = key_len(ctx, heap, instance);
    let mut places = Vec::new();
    let mut outcomes = Vec::new();
    let mut m = 0;
    while m < n {
        let q = key_place(ctx, heap, instance, m);
        match get(memo, q) {
            None => return KeyRead::Need(q),
            Some(o) => {
                places.push(q);
                outcomes.push(o);
            }
        }
        m += 1;
    }
    KeyRead::Got(places, outcomes)
}

/// The element of a list or a table: the thunk of the list, or the instance of the row.
enum Source {
    Thunk(usize),
    Instance(usize),
}

/// The source of the element `k` of a list or a table value.
fn element_source(heap: &Heap, v: usize, k: usize) -> Source {
    match &heap.cells[v] {
        Cell::List(s) => Source::Thunk(heap.ids_of(*s)[k]),
        Cell::Keyed(r, _) => Source::Instance(heap.rows_of(*r)[k].instance),
        _ => panic!("BUG: the value of a list operand is a list or a table"),
    }
}

/// What reading an element of `unique` and `index` gives: the place it needs, or the places it
/// reads and what it is.
enum ElementRead {
    Need(Place),
    Got(Vec<Place>, Item),
}

/// Read the element `k` of a list or a table: its thunk, and for an instance the members of its
/// key (Lean `Keys`).
fn element_read(ctx: Ctx, heap: &mut Heap, memo: &Memo, v: usize, k: usize) -> ElementRead {
    match element_source(heap, v, k) {
        Source::Instance(instance) => match key_read(ctx, heap, memo, instance) {
            KeyRead::Need(q) => ElementRead::Need(q),
            KeyRead::Got(places, outcomes) => {
                ElementRead::Got(places, Item::Row(instance, outcomes))
            }
        },
        Source::Thunk(t) => match force(heap, memo, t) {
            Forced::Need(q) => ElementRead::Need(q),
            Forced::Got(mut reads, o) => match o {
                Outcome::Violation(_) => ElementRead::Got(reads, Item::NoValue(o)),
                Outcome::Val(x) => {
                    let instance = match instance_of_value(heap, x) {
                        Some(instance) => instance,
                        None => panic!(
                            "BUG: no rule applies: an element of a keyed list is an instance"
                        ),
                    };
                    match key_read(ctx, heap, memo, instance) {
                        KeyRead::Need(q) => ElementRead::Need(q),
                        KeyRead::Got(places, outcomes) => {
                            let mut j = 0;
                            while j < places.len() {
                                reads.push(places[j]);
                                j += 1;
                            }
                            ElementRead::Got(reads, Item::Listed(x, outcomes))
                        }
                    }
                }
            },
        },
    }
}

/// The outcomes that `unique` and `index` read, in order: for every element its instance and the
/// members of its key, or what is no value (the value of the instance of a row is made here).
fn item_outcomes(heap: &mut Heap, items: &[Item]) -> Vec<Outcome> {
    let mut os = Vec::new();
    let mut i = 0;
    while i < items.len() {
        match &items[i] {
            Item::NoValue(o) => os.push(*o),
            Item::Listed(x, outcomes) => {
                os.push(Outcome::Val(*x));
                let mut k = 0;
                while k < outcomes.len() {
                    os.push(outcomes[k]);
                    k += 1;
                }
            }
            Item::Row(instance, outcomes) => {
                os.push(Outcome::Val(value_inst(heap, *instance)));
                let mut k = 0;
                while k < outcomes.len() {
                    os.push(outcomes[k]);
                    k += 1;
                }
            }
        }
        i += 1;
    }
    os
}

/// `unique` and `index`: for every element, in order, its instance and the members of its key,
/// all of them read (Lean `Step.unique`, `Step.index`, `Keys`). An element is taken when it is
/// read, and a table adds no cell for its rows until all is read. The elements are looked at from
/// the element `cursor` on; when none needs a place, all of them are read in one pass.
fn step_keyed(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    l: usize,
    index: bool,
    cursor: usize,
) -> Stepped {
    let (p, v, n) = match list_operand(heap, memo, place.frame, l) {
        ListRead::Need(p) => return Stepped::Need(p, 0),
        ListRead::Pass(p, o) => return Stepped::Done(one_read(p), o),
        ListRead::Elements(p, v, n) => (p, v, n),
    };
    let mut i = cursor;
    while i < n {
        if let ElementRead::Need(q) = element_read(ctx, heap, memo, v, i) {
            return Stepped::Need(q, i);
        }
        i += 1;
    }
    let mut reads = one_read(p);
    let mut items: Vec<Item> = Vec::new();
    let mut i = 0;
    while i < n {
        match element_read(ctx, heap, memo, v, i) {
            ElementRead::Need(_) => {
                panic!("BUG: an element that a rule reads in its last pass needs a place")
            }
            ElementRead::Got(rs, item) => {
                let mut j = 0;
                while j < rs.len() {
                    reads.push(rs[j]);
                    j += 1;
                }
                items.push(item);
            }
        }
        i += 1;
    }
    let os = item_outcomes(heap, &items);
    match strict(heap, &os) {
        Strict::Violation(o) => Stepped::Done(reads, o),
        Strict::Values(vs) => {
            let out = keyed_out(ctx, heap, place.frame, index, &vs);
            done_or_bug!(reads, out, "a table of rows")
        }
    }
}

/// `lookup` (Lean `Step.lookup`).
fn step_lookup(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    t: usize,
    ks: &[usize],
) -> Stepped {
    let mut exprs = Vec::new();
    exprs.push(t);
    let mut i = 0;
    while i < ks.len() {
        exprs.push(ks[i]);
        i += 1;
    }
    let reads = places_of(place.frame, &exprs);
    match gather(memo, &reads) {
        Gathered::Need(p) => Stepped::Need(p, 0),
        Gathered::Got(os) => match strict(heap, &os) {
            Strict::Violation(o) => Stepped::Done(reads, o),
            Strict::Values(vs) => {
                let out = lookup_out(ctx, heap, place.frame, &vs);
                done_or_bug!(reads, out, "a lookup in a table by keys")
            }
        },
    }
}
