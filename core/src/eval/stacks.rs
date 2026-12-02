//! Stacks of items that are `Copy`, as a vector and the number of items in use (`top`). A push
//! overwrites the slot at `top` or extends the vector; a pop copies the item out by index.

use crate::eval::outcome::Place;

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

/// A stack of places.
pub struct PlaceStack {
    items: Vec<Place>,
    top: usize,
}

impl PlaceStack {
    pub fn new() -> PlaceStack {
        PlaceStack {
            items: Vec::new(),
            top: 0,
        }
    }

    pub fn push(&mut self, p: Place) {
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

    /// The place on top; the stack must not be empty.
    pub fn pop(&mut self) -> Place {
        self.top -= 1;
        self.items[self.top]
    }
}

impl Default for PlaceStack {
    fn default() -> PlaceStack {
        PlaceStack::new()
    }
}
