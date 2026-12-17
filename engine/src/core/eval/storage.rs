//! Checked growth of a vector. The host supplies its physical layout and allocation result.

/// The first machine operation that could not be completed.
pub enum Stop {
    Index,
    Layout,
    Refused,
}

/// Both calls preserve the length and elements. A successful growth provides
/// at least the requested capacity. A refusal concerns the minimum required size.
pub trait Storage {
    /// Current capacity in elements and the size of one element in bytes.
    fn layout<T>(&self, values: &mut Vec<T>) -> (usize, usize);
    /// Called only when count exceeds capacity and the byte size fits isize.
    fn grow<T>(&mut self, values: &mut Vec<T>, count: usize) -> bool;
}

/// Make room for a total of count elements, including the ones already present.
pub fn reserve<T, M: Storage>(host: &mut M, cells: &mut Vec<T>, count: usize) -> Result<(), Stop> {
    let (capacity, stride) = host.layout(cells);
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

/// Return the new element's index. On failure the vector is unchanged.
pub fn append<T, M: Storage>(host: &mut M, cells: &mut Vec<T>, value: T) -> Result<usize, Stop> {
    let index = cells.len();
    reserve_index(host, cells, index)?;
    cells.push(value);
    Ok(index)
}

/// Make room up to and including index.
pub fn reserve_index<T, M: Storage>(
    host: &mut M,
    cells: &mut Vec<T>,
    index: usize,
) -> Result<(), Stop> {
    match index.checked_add(1) {
        Some(count) => reserve(host, cells, count),
        None => Err(Stop::Index),
    }
}
