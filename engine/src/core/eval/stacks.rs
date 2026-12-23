//! Stacks of items that are `Copy`, as a vector and the number of items in use (`top`). A push
//! overwrites the slot at `top` or extends the vector; a pop copies the item out by index.

use crate::eval::cells::frame_instance;
use crate::eval::context::Ctx;
use crate::eval::heap::Heap;
use crate::eval::outcome::{Entry, Memo, Outcome, Place, Stepped};
use crate::eval::paths::NamedPaths;
use crate::eval::steps::{
    arithmetic_step, compares, try_choose, try_junction_at, try_step_apply, try_step_binder,
    try_step_list, try_step_name, try_step_pair, try_step_project, try_step_size_of, try_step_veto,
    try_strict_step, PairKind, StrictAction, StrictKind,
};
use crate::eval::steps_lists::{Body, Kind};
use crate::eval::storage::{self, Stop, Storage};
use crate::ir::program::Node;
use crate::plan::typing::Slot;

/// A place on the stack of the machine and the cursor that it is stepped with.
#[derive(Clone, Copy)]
pub struct Pending {
    pub place: Place,
    pub cursor: usize,
}

/// A stack of numbers.
pub struct IdStack {
    items: Vec<usize>,
    top: usize,
}

impl IdStack {
    pub fn new() -> IdStack {
        IdStack {
            items: Vec::new(),
            top: 0,
        }
    }

    /// Reuse a popped slot or acquire space before advancing the top.
    pub fn try_push<M: Storage>(&mut self, host: &mut M, x: usize) -> Result<(), Stop> {
        storage::reserve_index(host, &mut self.items, self.top)?;
        self.push(x);
        Ok(())
    }

    pub fn push(&mut self, x: usize) {
        if self.top < self.items.len() {
            self.items[self.top] = x;
        } else {
            self.items.push(x);
        }
        self.top += 1;
    }

    pub fn is_empty(&self) -> bool {
        self.top == 0
    }

    /// The number of items.
    pub fn len(&self) -> usize {
        self.top
    }

    /// The item on top; the stack must not be empty.
    pub fn pop(&mut self) -> usize {
        self.top -= 1;
        self.items[self.top]
    }
}

impl Default for IdStack {
    fn default() -> IdStack {
        IdStack::new()
    }
}

/// A stack of places, each with its cursor.
pub struct PlaceStack {
    items: Vec<Pending>,
    top: usize,
}

impl PlaceStack {
    pub fn new() -> PlaceStack {
        PlaceStack {
            items: Vec::new(),
            top: 0,
        }
    }

    /// Reuse a popped slot or acquire space before advancing the top.
    pub fn try_push<M: Storage>(&mut self, host: &mut M, p: Pending) -> Result<(), Stop> {
        storage::reserve_index(host, &mut self.items, self.top)?;
        self.push(p);
        Ok(())
    }

    pub fn push(&mut self, p: Pending) {
        if self.top < self.items.len() {
            self.items[self.top] = p;
        } else {
            self.items.push(p);
        }
        self.top += 1;
    }

    pub fn is_empty(&self) -> bool {
        self.top == 0
    }

    /// The place on top and its cursor; the stack must not be empty.
    pub fn pop(&mut self) -> Pending {
        self.top -= 1;
        self.items[self.top]
    }
}

impl Default for PlaceStack {
    fn default() -> PlaceStack {
        PlaceStack::new()
    }
}

/// The same depth-first traversal serves a stack that the allocator of the program grows, and a
/// host that can refuse a stack allocation.
pub(crate) trait WorkStack: Slot<Vec<Place>> {
    fn step(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        named: &mut NamedPaths,
        pending: Pending,
        keep: bool,
    ) -> Result<Stepped, Stop>;
    fn places(&mut self, count: usize) -> Result<Vec<Place>, Stop>;
    fn memo(&mut self, roots: usize) -> Result<Memo, Stop>;
    fn record(&mut self, memo: &mut Memo, entry: Entry) -> Result<(), Stop>;
    fn schedule(&mut self, pending: Pending) -> Result<(), Stop>;
    /// Whether no place is scheduled.
    fn is_idle(&self) -> bool;
    /// The place scheduled last and its cursor; a place must be scheduled.
    fn take(&mut self) -> Pending;
}

impl<T> Slot<T> for PlaceStack {
    fn store(&mut self, row: &mut Vec<T>, entry: T) -> Result<(), Stop> {
        crate::plan::occurrences::Direct.store(row, entry)
    }
}

/// Step and memo operations shared by the evaluation stack and the path
/// traversal of a supplied amount. A path can finish a place without
/// scheduling a separate stack.
pub(super) trait VisitBuffer {
    fn visit(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        named: &mut NamedPaths,
        pending: Pending,
        keep: bool,
    ) -> Result<Stepped, Stop>;
    fn begin_memo(&mut self, roots: usize) -> Result<Memo, Stop>;
    fn publish(&mut self, memo: &mut Memo, entry: Entry) -> Result<(), Stop>;
}

impl VisitBuffer for crate::plan::occurrences::Direct {
    fn visit(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        named: &mut NamedPaths,
        pending: Pending,
        keep: bool,
    ) -> Result<Stepped, Stop> {
        named.step(ctx, heap, memo, pending.place, pending.cursor, keep)
    }

    fn begin_memo(&mut self, roots: usize) -> Result<Memo, Stop> {
        Ok(Memo::with_capacity(roots))
    }

    fn publish(&mut self, memo: &mut Memo, entry: Entry) -> Result<(), Stop> {
        memo.push(entry);
        Ok(())
    }
}

impl<M: Storage> VisitBuffer for M {
    fn visit(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        named: &mut NamedPaths,
        pending: Pending,
        keep: bool,
    ) -> Result<Stepped, Stop> {
        match &ctx.program.exprs.nodes[pending.place.expr] {
            Node::Given(label, fallback) => {
                named.try_given(ctx, heap, memo, pending, (*label, *fallback), self)
            }
            _ => try_operation(ctx, heap, memo, pending, keep, self),
        }
    }

    fn begin_memo(&mut self, roots: usize) -> Result<Memo, Stop> {
        Memo::try_with_capacity(roots, self)
    }

    fn publish(&mut self, memo: &mut Memo, entry: Entry) -> Result<(), Stop> {
        memo.try_push(entry, self)
    }
}

impl WorkStack for PlaceStack {
    fn step(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        named: &mut NamedPaths,
        pending: Pending,
        keep: bool,
    ) -> Result<Stepped, Stop> {
        crate::plan::occurrences::Direct.visit(ctx, heap, memo, named, pending, keep)
    }

    fn places(&mut self, count: usize) -> Result<Vec<Place>, Stop> {
        Ok(Vec::with_capacity(count))
    }

    fn memo(&mut self, roots: usize) -> Result<Memo, Stop> {
        crate::plan::occurrences::Direct.begin_memo(roots)
    }

    fn record(&mut self, memo: &mut Memo, entry: Entry) -> Result<(), Stop> {
        crate::plan::occurrences::Direct.publish(memo, entry)
    }

    fn schedule(&mut self, pending: Pending) -> Result<(), Stop> {
        storage::room(self.top)?;
        self.push(pending);
        Ok(())
    }

    fn is_idle(&self) -> bool {
        self.is_empty()
    }

    fn take(&mut self) -> Pending {
        self.pop()
    }
}

pub(crate) struct CheckedStack<M> {
    pub stack: PlaceStack,
    pub host: M,
}

impl<T, M: Storage> Slot<T> for CheckedStack<M> {
    fn store(&mut self, row: &mut Vec<T>, entry: T) -> Result<(), Stop> {
        self.host.store(row, entry)
    }
}

/// Shared evaluation of a node whose input does not require path resolution.
pub(super) fn try_operation<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    pending: Pending,
    keep: bool,
    host: &mut M,
) -> Result<Stepped, Stop> {
    let value = match &ctx.program.exprs.nodes[pending.place.expr] {
        Node::Boolean(b) => heap.try_bool(*b, host)?,
        Node::Number(q) => heap.try_number(q, host)?,
        Node::Text(s) => heap.try_text(s, host)?,
        Node::SelfInstance => {
            let instance = frame_instance(heap, pending.place.frame);
            heap.try_inst(instance, host)?
        }
        Node::Name(l) => return try_step_name(ctx, heap, memo, pending.place, *l, keep, host),
        Node::Binder(k) => return try_step_binder(heap, memo, pending.place, *k, host),
        Node::Project(e, l, _, _) => {
            let operand = Place {
                frame: pending.place.frame,
                expr: *e,
            };
            return try_step_project(ctx, heap, memo, operand, *l, host);
        }
        Node::Apply(f, n, args) => return try_step_apply(heap, pending.place, *f, *n, args, host),
        Node::List(items, _) => return try_step_list(heap, pending.place, items, host),
        Node::And(es) => {
            return try_junction_at(heap, memo, pending.place, false, es, pending.cursor, host)
        }
        Node::Or(es) => {
            return try_junction_at(heap, memo, pending.place, true, es, pending.cursor, host)
        }
        Node::Prim(op, es) if es.len() == 2 && compares(*op) => {
            return try_step_pair(
                heap,
                memo,
                pending.place,
                PairKind::Compare(*op),
                es,
                keep,
                host,
            )
        }
        Node::Prim(op, es) if arithmetic_step(*op, es.len()) => {
            if es.len() == 2 {
                return try_step_pair(
                    heap,
                    memo,
                    pending.place,
                    PairKind::Arithmetic(ctx, *op),
                    es,
                    keep,
                    host,
                );
            }
            return try_strict_step(
                ctx,
                heap,
                memo,
                pending.place,
                StrictAction::Primitive(*op),
                es,
                host,
            );
        }
        Node::First(list) => {
            return crate::eval::steps_lists::try_step_end(
                ctx,
                heap,
                memo,
                pending.place,
                *list,
                true,
                host,
            )
        }
        Node::Last(list) => {
            return crate::eval::steps_lists::try_step_end(
                ctx,
                heap,
                memo,
                pending.place,
                *list,
                false,
                host,
            )
        }
        Node::Given(..) => panic!("BUG: a given must resolve its input before dispatch"),
        Node::Unique(list) => {
            return crate::eval::steps_lists::try_step_keyed(
                ctx,
                heap,
                memo,
                pending.place,
                (*list, false),
                pending.cursor,
                host,
            )
        }
        Node::Index(list) => {
            return crate::eval::steps_lists::try_step_keyed(
                ctx,
                heap,
                memo,
                pending.place,
                (*list, true),
                pending.cursor,
                host,
            )
        }
        Node::Lookup(table, keys) => {
            return crate::eval::steps_lists::try_step_lookup(
                ctx,
                heap,
                memo,
                pending.place,
                *table,
                keys,
                host,
            )
        }
        Node::Find(list, condition) => {
            return crate::eval::steps_lists::try_step_find(
                ctx,
                heap,
                memo,
                pending.place,
                Body {
                    l: *list,
                    expr: *condition,
                },
                pending.cursor,
                host,
            )
        }
        Node::Filter(list, condition) => {
            return crate::eval::steps_lists::try_elementwise(
                ctx,
                heap,
                memo,
                pending.place,
                (
                    Body {
                        l: *list,
                        expr: *condition,
                    },
                    Kind::Filter,
                ),
                pending.cursor,
                host,
            )
        }
        Node::Sort(list, key, direction) => {
            return crate::eval::steps_lists::try_elementwise(
                ctx,
                heap,
                memo,
                pending.place,
                (
                    Body {
                        l: *list,
                        expr: *key,
                    },
                    Kind::Sort(matches!(direction, crate::ir::syntax::Direction::Desc)),
                ),
                pending.cursor,
                host,
            )
        }
        Node::Sum(list, body, ty) => {
            return crate::eval::steps_lists::try_elementwise(
                ctx,
                heap,
                memo,
                pending.place,
                (
                    Body {
                        l: *list,
                        expr: *body,
                    },
                    Kind::Sum(ty),
                ),
                pending.cursor,
                host,
            )
        }
        Node::Product(list, body) => {
            return crate::eval::steps_lists::try_elementwise(
                ctx,
                heap,
                memo,
                pending.place,
                (
                    Body {
                        l: *list,
                        expr: *body,
                    },
                    Kind::Product,
                ),
                pending.cursor,
                host,
            )
        }
        Node::Any(list, condition) => {
            return crate::eval::steps_lists::try_step_quantifier(
                heap,
                memo,
                pending.place,
                Body {
                    l: *list,
                    expr: *condition,
                },
                true,
                pending.cursor,
                host,
            )
        }
        Node::All(list, condition) => {
            return crate::eval::steps_lists::try_step_quantifier(
                heap,
                memo,
                pending.place,
                Body {
                    l: *list,
                    expr: *condition,
                },
                false,
                pending.cursor,
                host,
            )
        }
        Node::Map(list, body) => {
            return crate::eval::steps_lists::try_step_map(
                heap,
                memo,
                pending.place,
                *list,
                *body,
                host,
            )
        }
        Node::Unit(factors) => {
            return crate::eval::steps::try_step_unit(ctx, heap, memo, pending.place, factors, host)
        }
        Node::SizeOf(m, u) => {
            return try_step_size_of(ctx, heap, memo, pending.place, *m, *u, host)
        }
        Node::Top(a, b) => {
            return try_strict_step(
                ctx,
                heap,
                memo,
                pending.place,
                StrictAction::Top,
                &[*a, *b],
                host,
            )
        }
        Node::Append(a, b) => {
            return try_strict_step(
                ctx,
                heap,
                memo,
                pending.place,
                StrictAction::Append,
                &[*a, *b],
                host,
            )
        }
        Node::Lower(e) => {
            return try_strict_step(
                ctx,
                heap,
                memo,
                pending.place,
                StrictAction::Interval(StrictKind::Lower),
                &[*e],
                host,
            )
        }
        Node::Upper(e) => {
            return try_strict_step(
                ctx,
                heap,
                memo,
                pending.place,
                StrictAction::Interval(StrictKind::Upper),
                &[*e],
                host,
            )
        }
        Node::Range(a, b) => {
            return try_strict_step(
                ctx,
                heap,
                memo,
                pending.place,
                StrictAction::Interval(StrictKind::Range),
                &[*a, *b],
                host,
            )
        }
        Node::Member(x, r) => {
            return try_strict_step(
                ctx,
                heap,
                memo,
                pending.place,
                StrictAction::Interval(StrictKind::Member),
                &[*x, *r],
                host,
            )
        }
        Node::Violate(goal, es, _) => {
            return try_strict_step(
                ctx,
                heap,
                memo,
                pending.place,
                StrictAction::Stated(*goal),
                es,
                host,
            )
        }
        Node::Choose(d, bs, _) => return try_choose(heap, memo, pending.place, *d, bs, keep, host),
        Node::IsVeto(expr) => {
            let operand = Place {
                frame: pending.place.frame,
                expr: *expr,
            };
            return try_step_veto(heap, memo, operand, keep, host);
        }
        Node::Prim(_, _) => {
            return Ok(crate::eval::steps::step_with_reads(
                ctx,
                heap,
                memo,
                pending.place,
                pending.cursor,
                keep,
            ))
        }
    };
    Ok(Stepped::Done(Vec::new(), Outcome::Val(value)))
}

impl<M: Storage> WorkStack for CheckedStack<M> {
    fn step(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        named: &mut NamedPaths,
        pending: Pending,
        keep: bool,
    ) -> Result<Stepped, Stop> {
        self.host.visit(ctx, heap, memo, named, pending, keep)
    }

    fn places(&mut self, count: usize) -> Result<Vec<Place>, Stop> {
        use crate::plan::premises::TableBuffer;
        self.host.fresh(count)
    }

    fn memo(&mut self, roots: usize) -> Result<Memo, Stop> {
        self.host.begin_memo(roots)
    }

    fn record(&mut self, memo: &mut Memo, entry: Entry) -> Result<(), Stop> {
        self.host.publish(memo, entry)
    }

    fn schedule(&mut self, pending: Pending) -> Result<(), Stop> {
        self.stack.try_push(&mut self.host, pending)
    }

    fn is_idle(&self) -> bool {
        self.stack.is_empty()
    }

    fn take(&mut self) -> Pending {
        self.stack.pop()
    }
}
