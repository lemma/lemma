//! Stacks of items that are `Copy`, as a vector and the number of items in use (`top`). A push
//! overwrites the slot at `top` or extends the vector; a pop copies the item out by index.

use crate::eval::outcome::{Entry, Memo, Place};
use crate::eval::storage::{self, Stop, Storage};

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
pub(crate) trait WorkStack {
    fn places(&mut self, count: usize) -> Result<Vec<Place>, Stop>;
    fn memo(&mut self, roots: usize) -> Result<Memo, Stop>;
    fn record(&mut self, memo: &mut Memo, entry: Entry) -> Result<(), Stop>;
    fn schedule(&mut self, pending: Pending) -> Result<(), Stop>;
    /// Whether no place is scheduled.
    fn is_idle(&self) -> bool;
    /// The place scheduled last and its cursor; a place must be scheduled.
    fn take(&mut self) -> Pending;
}

impl WorkStack for PlaceStack {
    fn places(&mut self, count: usize) -> Result<Vec<Place>, Stop> {
        Ok(Vec::with_capacity(count))
    }

    fn memo(&mut self, roots: usize) -> Result<Memo, Stop> {
        Ok(Memo::with_capacity(roots))
    }

    fn record(&mut self, memo: &mut Memo, entry: Entry) -> Result<(), Stop> {
        memo.push(entry);
        Ok(())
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

impl<M: Storage> WorkStack for CheckedStack<M> {
    fn places(&mut self, count: usize) -> Result<Vec<Place>, Stop> {
        use crate::plan::premises::TableBuffer;
        self.host.fresh(count)
    }

    fn memo(&mut self, roots: usize) -> Result<Memo, Stop> {
        Memo::try_with_capacity(roots, &mut self.host)
    }

    fn record(&mut self, memo: &mut Memo, entry: Entry) -> Result<(), Stop> {
        memo.try_push(entry, &mut self.host)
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
