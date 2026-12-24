use crate::eval::storage::Storage;

// The work stack owns its handle. Borrow the caller's host so that a
// subsequent traversal continues from the last successful reservation.
impl<M: Storage> Storage for &mut M {
    fn layout<T, const STACK: bool>(&self, values: &mut Vec<T>) -> (usize, usize) {
        (**self).layout::<T, STACK>(values)
    }

    fn grow<T>(&mut self, values: &mut Vec<T>, count: usize) -> bool {
        (**self).grow(values, count)
    }
}
