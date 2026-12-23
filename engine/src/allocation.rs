//! Physical vector layout and allocation for Core's checked growth operations.
use crate::verified::eval::storage::Storage;

/// A storage host for checked Core operations. A request fails only if the
/// required capacity cannot be reserved, even without any spare slots.
pub fn allocator() -> impl Storage {
    Allocation::Growing
}

// The 64-bit report vector bound uses this maximum element size.
const _: () = assert!(size_of::<crate::verified::plan::reports::Report>() <= 128);
// The scope queue proof allows 32 bytes on wasm32 and 64 bytes on a 64-bit host.
const _: () =
    assert!(size_of::<crate::verified::plan::scope_reasons::AnnPos>() <= usize::BITS as usize);

const _: () = assert!(size_of::<crate::verified::plan::typing_reasons::Pending>() <= 128);
const _: () = assert!(size_of::<(Vec<usize>, bool)>() <= 128);
const _: () = assert!(size_of::<crate::verified::plan::ranking_reasons::Walked>() <= 128);
const _: () = assert!(size_of::<crate::verified::plan::ranking_reasons::Found>() <= 128);

// Both incoming vectors already fit before reserving cells for the root.
const _: () = assert!(size_of::<crate::verified::ir::program::Member>() >= 4);
const _: () = assert!(size_of::<crate::verified::eval::heap::Cell>() >= 4);
const _: () = assert!(size_of::<crate::verified::eval::heap::Cell>() <= 96);
const _: () = assert!(size_of::<Vec<crate::verified::eval::heap::Arg>>() <= 24);
const _: () = assert!(size_of::<crate::verified::eval::outcome::Place>() <= 16);
const _: () = assert!(size_of::<crate::verified::eval::outcome::Entry>() <= 32);
const _: () = assert!(size_of::<crate::verified::eval::outcome::Explained>() <= 56);
const _: () = assert!(size_of::<Vec<crate::verified::eval::outcome::Place>>() <= 24);
const _: () = assert!(size_of::<crate::verified::eval::stacks::Pending>() <= 24);
const _: () = assert!(size_of::<usize>() <= 8);

pub(crate) enum Allocation {
    #[cfg(all(test, feature = "runtime"))]
    Exact,
    Growing,
}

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

impl Storage for Allocation {
    fn layout<T, const STACK: bool>(&self, values: &mut Vec<T>) -> (usize, usize) {
        (values.capacity(), size_of::<T>())
    }

    fn grow<T>(&mut self, values: &mut Vec<T>, count: usize) -> bool {
        let additional = count - values.len();
        // An allocator may refuse spare capacity while the required size still fits.
        if matches!(self, Self::Growing) && values.try_reserve(additional).is_ok() {
            return true;
        }
        values.try_reserve_exact(additional).is_ok()
    }
}
