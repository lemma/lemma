//! The places read on the ways to the instances at paths, each kept once: a way has the places that
//! its last step reads and the ways that lead to that step, so the ways to the rows of a nested list
//! share the ways to the rows that enclose them.

use crate::eval::query::table::IdSet;

/// One way: the places that its last step reads (ids of the `PlaceTable`), and the ways before it.
pub struct Way {
    pub own: IdSet,
    pub before: IdSet,
}

/// The ways made so far. A way only leads from older ways.
pub struct Ways {
    ways: Vec<Way>,
}

impl Ways {
    /// The way that reads nothing, at the position `0`.
    pub fn new() -> Ways {
        let mut ways = Ways { ways: Vec::new() };
        ways.add(IdSet::new(), IdSet::new());
        ways
    }

    /// Add a way. Its position.
    pub fn add(&mut self, own: IdSet, before: IdSet) -> usize {
        self.ways.push(Way { own, before });
        self.ways.len() - 1
    }

    /// How many ways there are.
    pub fn count(&self) -> usize {
        self.ways.len()
    }

    /// A way by its position.
    pub fn way(&self, k: usize) -> &Way {
        &self.ways[k]
    }

    /// Every place read on some ways, added to a set.
    pub fn places(&self, of: &IdSet, into: &mut IdSet) {
        let mut met = of.copy();
        let mut i = 0;
        while i < met.items.len() {
            let w = &self.ways[met.items[i]];
            into.insert_all(&w.own);
            met.insert_all(&w.before);
            i += 1;
        }
    }
}

impl Default for Ways {
    fn default() -> Ways {
        Ways::new()
    }
}

#[cfg(test)]
thread_local! {
    static STACK_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The places put on a `NeedStack` on the thread (tests), and reset.
#[cfg(test)]
pub(crate) fn take_stack_steps() -> usize {
    STACK_STEPS.with(|c| c.replace(0))
}

/// The places that are needed and not computed yet, the one to compute first on top. Each place is
/// on it once, and one that is needed again moves to the top without a search.
pub struct NeedStack {
    /// Per place id: the place below it and the place above it, when it is on the stack.
    links: Vec<Option<Link>>,
    top: Option<usize>,
    /// The number of places on it.
    pub len: usize,
}

#[derive(Clone, Copy)]
struct Link {
    below: Option<usize>,
    above: Option<usize>,
}

impl NeedStack {
    pub fn new() -> NeedStack {
        NeedStack {
            links: Vec::new(),
            top: None,
            len: 0,
        }
    }

    /// The place on top.
    pub fn top(&self) -> Option<usize> {
        self.top
    }

    /// Take a place off the stack, when it is on it.
    pub fn remove(&mut self, id: usize) {
        if id >= self.links.len() {
            return;
        }
        if let Some(l) = self.links[id] {
            match l.above {
                Some(a) => self.set_below(a, l.below),
                None => self.top = l.below,
            }
            if let Some(b) = l.below {
                self.set_above(b, l.above);
            }
            self.links[id] = None;
            self.len -= 1;
        }
    }

    /// Put a place on top: moved there when it is on the stack already.
    pub fn push(&mut self, id: usize) {
        #[cfg(test)]
        STACK_STEPS.with(|c| c.set(c.get() + 1));
        self.remove(id);
        while self.links.len() <= id {
            self.links.push(None);
        }
        if let Some(t) = self.top {
            self.set_above(t, Some(id));
        }
        self.links[id] = Some(Link {
            below: self.top,
            above: None,
        });
        self.top = Some(id);
        self.len += 1;
    }

    fn set_below(&mut self, id: usize, below: Option<usize>) {
        match self.links[id] {
            Some(l) => {
                self.links[id] = Some(Link {
                    below,
                    above: l.above,
                })
            }
            None => panic!("BUG: a neighbour on the stack is on the stack"),
        }
    }

    fn set_above(&mut self, id: usize, above: Option<usize>) {
        match self.links[id] {
            Some(l) => {
                self.links[id] = Some(Link {
                    below: l.below,
                    above,
                })
            }
            None => panic!("BUG: a neighbour on the stack is on the stack"),
        }
    }
}

impl Default for NeedStack {
    fn default() -> NeedStack {
        NeedStack::new()
    }
}
