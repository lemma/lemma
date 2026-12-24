//! Checked growth of a vector. The host supplies its physical layout and allocation result.

/// The first machine operation that could not be completed.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug))]
pub enum Stop {
    Index,
    Layout,
    Refused,
}

/// Whether what a run holds leaves indices for its next step: at most an eighth of those there are.
/// A step adds less than the rest, so no index of it overflows.
pub fn room(items: usize) -> Result<(), Stop> {
    if items > usize::MAX / 8 {
        Err(Stop::Index)
    } else {
        Ok(())
    }
}

/// Whether one step can go through some items: at most a 64th of the indices there are, since a step
/// adds several cells for each.
pub fn step_room(items: usize) -> Result<(), Stop> {
    if items > usize::MAX / 64 {
        Err(Stop::Index)
    } else {
        Ok(())
    }
}

/// Whether a run has indices for the exponents of the dimensions of a program: they are of any
/// size, of up to 63 bits for each measure, so the measures are at most a 128th of the indices
/// there are.
pub fn measures_room(measures: usize) -> Result<(), Stop> {
    if measures > usize::MAX / 128 {
        Err(Stop::Index)
    } else {
        Ok(())
    }
}

/// Whether a step can go through every part of the key of every row of a list: at most an eighth of
/// the indices there are, like `room`, since it keeps each of those parts once.
pub fn keys_room(rows: usize, key: usize) -> Result<(), Stop> {
    if rows > usize::MAX / 8 / (key + 1) {
        Err(Stop::Index)
    } else {
        Ok(())
    }
}

/// Both calls preserve the length and elements. A successful growth provides
/// at least the requested capacity. A refusal concerns the minimum required size.
pub trait Storage {
    /// A count of elements that the vector has room for, at least its length, and the size of one
    /// element in bytes. The shipped host reports the length. STACK distinguishes a temporary stack
    /// from a simultaneous output of the same type: a host can report more room for one of them.
    fn layout<T, const STACK: bool>(&self, values: &mut Vec<T>) -> (usize, usize);
    /// Called only when count exceeds the reported count and the byte size fits isize.
    fn grow<T>(&mut self, values: &mut Vec<T>, count: usize) -> bool;
}

/// Make room for a total of count elements, including the ones already present.
pub fn reserve<T, M: Storage>(host: &mut M, cells: &mut Vec<T>, count: usize) -> Result<(), Stop> {
    reserve_for::<T, M, false>(host, cells, count)
}

fn reserve_for<T, M: Storage, const STACK: bool>(
    host: &mut M,
    cells: &mut Vec<T>,
    count: usize,
) -> Result<(), Stop> {
    let (capacity, stride) = host.layout::<T, STACK>(cells);
    if count <= capacity {
        return Ok(());
    }
    let bytes = match count.checked_mul(stride) {
        Some(n) => n,
        None => return Err(Stop::Layout),
    };
    if bytes > usize::MAX / 2 {
        return Err(Stop::Layout);
    }
    if host.grow(cells, count) {
        Ok(())
    } else {
        Err(Stop::Refused)
    }
}

/// Double the hash index without wrapping the slot count.
pub(crate) fn grown_count(n: usize) -> usize {
    if n <= usize::MAX / 2 {
        n * 2
    } else {
        usize::MAX
    }
}

/// Fill a reserved index with empty slots.
pub(crate) fn clear_slots(mut slots: Vec<usize>, count: usize) -> Vec<usize> {
    while slots.len() < count {
        slots.push(0);
    }
    slots
}

/// Return the new element's index. On failure the vector is unchanged.
pub fn append<T, M: Storage>(host: &mut M, cells: &mut Vec<T>, value: T) -> Result<usize, Stop> {
    append_for::<T, M, false>(host, cells, value)
}

pub(crate) fn append_for<T, M: Storage, const STACK: bool>(
    host: &mut M,
    cells: &mut Vec<T>,
    value: T,
) -> Result<usize, Stop> {
    let index = cells.len();
    reserve_index_for::<T, M, STACK>(host, cells, index)?;
    cells.push(value);
    Ok(index)
}

/// Make room up to and including index.
pub fn reserve_index<T, M: Storage>(
    host: &mut M,
    cells: &mut Vec<T>,
    index: usize,
) -> Result<(), Stop> {
    reserve_index_for::<T, M, false>(host, cells, index)
}

fn reserve_index_for<T, M: Storage, const STACK: bool>(
    host: &mut M,
    cells: &mut Vec<T>,
    index: usize,
) -> Result<(), Stop> {
    match index.checked_add(1) {
        Some(count) => reserve_for::<T, M, STACK>(host, cells, count),
        None => Err(Stop::Index),
    }
}

#[cfg(test)]
pub(crate) struct Reservations {
    pub(crate) sizes: Vec<usize>,
    pub(crate) grants: usize,
}

#[cfg(test)]
impl Reservations {
    /// Start with a prior request, then refuse each new reservation in turn.
    pub(crate) fn check_prefixes<T>(run: impl Fn(&mut Self) -> Result<T, Stop>) -> T {
        let mut granted = Reservations {
            sizes: vec![13],
            grants: usize::MAX,
        };
        let result = run(&mut granted).unwrap();
        assert_eq!(granted.sizes[0], 13);
        for grants in 1..granted.sizes.len() {
            let mut host = Reservations {
                sizes: vec![13],
                grants,
            };
            assert!(matches!(run(&mut host), Err(Stop::Refused)));
            assert_eq!(host.sizes, granted.sizes[..=grants]);
        }
        result
    }
}

#[cfg(test)]
impl Storage for Reservations {
    fn layout<T, const STACK: bool>(&self, values: &mut Vec<T>) -> (usize, usize) {
        (values.capacity(), size_of::<T>())
    }

    fn grow<T>(&mut self, values: &mut Vec<T>, count: usize) -> bool {
        self.sizes.push(count);
        self.sizes.len() <= self.grants && values.try_reserve_exact(count - values.len()).is_ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_run_has_room_for_an_eighth_of_the_indices_and_a_step_for_a_64th() {
        assert!(room(usize::MAX / 8).is_ok());
        assert!(matches!(room(usize::MAX / 8 + 1), Err(Stop::Index)));
        assert!(step_room(usize::MAX / 64).is_ok());
        assert!(matches!(step_room(usize::MAX / 64 + 1), Err(Stop::Index)));
        assert!(keys_room(usize::MAX / 8 / 3, 2).is_ok());
        assert!(matches!(
            keys_room(usize::MAX / 8 / 3 + 1, 2),
            Err(Stop::Index)
        ));
        assert!(measures_room(usize::MAX / 128).is_ok());
        assert!(matches!(
            measures_room(usize::MAX / 128 + 1),
            Err(Stop::Index)
        ));
    }
}
