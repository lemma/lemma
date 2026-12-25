//! The order of the keys that `required` gives: ascending by their paths, part by part from the
//! root (Lean `Key.Before`).

use super::machine::RequiredKeys;
use crate::eval::cells::path_step;
use crate::eval::heap::{Heap, Seg};
use crate::eval::storage::Stop;

/// The kind of a part and its number: labels come before applications, and those before
/// positions.
fn rank(part: Seg) -> (usize, usize) {
    match part {
        Seg::Label(l) => (0, l),
        Seg::Application(n) => (1, n),
        Seg::Position(j) => (2, j),
    }
}

/// The number of parts of a path.
fn length(heap: &Heap, mut path: usize) -> usize {
    let mut count = 0;
    loop {
        match path_step(heap, path) {
            None => return count,
            Some((before, _)) => {
                path = before;
                count += 1;
            }
        }
    }
}

/// The path without its last parts.
fn shortened(heap: &Heap, mut path: usize, mut parts: usize) -> usize {
    while parts > 0 {
        match path_step(heap, path) {
            None => panic!("BUG: a path is shortened by at most its parts"),
            Some((before, _)) => path = before,
        }
        parts -= 1;
    }
    path
}

/// Whether a path comes before another (Lean `Key.Before`). Both are read from the end, so the
/// difference that is read last is the first one from the root, and it decides. A path comes
/// before its extensions.
fn before(heap: &Heap, a: usize, b: usize) -> bool {
    let m = length(heap, a);
    let n = length(heap, b);
    let mut left = shortened(heap, a, m.saturating_sub(n));
    let mut right = shortened(heap, b, n.saturating_sub(m));
    let mut first = m < n;
    while left != right {
        match (path_step(heap, left), path_step(heap, right)) {
            (Some((l, x)), Some((r, y))) => {
                let (i, x) = rank(x);
                let (j, y) = rank(y);
                if i != j {
                    first = i < j;
                } else if x != y {
                    first = x < y;
                }
                left = l;
                right = r;
            }
            _ => panic!("BUG: paths of one length end together"),
        }
    }
    first
}

/// Let the key at a position sink below every later key under it, among the first `end` keys.
/// The keys under a position `i` are those at `2 * i + 1` and `2 * i + 2`.
fn sink(heap: &Heap, mut keys: Vec<usize>, mut at: usize, end: usize) -> Vec<usize> {
    while at < end / 2 {
        let mut under = 2 * at + 1;
        if under + 1 < end && before(heap, keys[under], keys[under + 1]) {
            under += 1;
        }
        if !before(heap, keys[at], keys[under]) {
            return keys;
        }
        keys.swap(at, under);
        at = under;
    }
    keys
}

/// The keys in ascending order: a heap sort in place, so that it asks no storage.
fn ascending(heap: &Heap, mut keys: Vec<usize>) -> Vec<usize> {
    let mut start = keys.len() / 2;
    while start > 0 {
        start -= 1;
        let end = keys.len();
        keys = sink(heap, keys, start, end);
    }
    let mut end = keys.len();
    while end > 1 {
        end -= 1;
        keys.swap(end, 0);
        keys = sink(heap, keys, 0, end);
    }
    keys
}

/// What `required` gives, with its keys in ascending order.
pub(crate) fn in_order(
    heap: &Heap,
    keys: Result<RequiredKeys, Stop>,
) -> Result<RequiredKeys, Stop> {
    match keys {
        Ok(RequiredKeys::Keys(ids)) => Ok(RequiredKeys::Keys(ascending(heap, ids))),
        Ok(RequiredKeys::All) => Ok(RequiredKeys::All),
        Err(stop) => Err(stop),
    }
}

#[cfg(test)]
mod tests {
    use super::{ascending, before};
    use crate::eval::cells::path_push;
    use crate::eval::heap::{Heap, Seg};

    fn path(heap: &mut Heap, parts: &[Seg]) -> usize {
        let mut path = 0;
        for part in parts {
            path = path_push(heap, path, *part);
        }
        path
    }

    #[test]
    fn keys_ascend_part_by_part_whatever_the_order_they_are_found_in() {
        use Seg::{Application, Label, Position};
        let mut heap = Heap::new();
        let parts: [&[Seg]; 9] = [
            &[],
            &[Label(1)],
            &[Label(1), Label(7)],
            &[Label(1), Application(0)],
            &[Label(1), Position(3), Label(9)],
            &[Label(1), Position(4), Label(0)],
            &[Label(2)],
            &[Application(1), Label(0)],
            &[Position(0)],
        ];
        // The cells are made from the last key to the first, so ids do not ascend with the keys.
        let mut sorted = Vec::new();
        for key in parts.iter().rev() {
            sorted.insert(0, path(&mut heap, key));
        }
        for i in 0..sorted.len() {
            for j in 0..sorted.len() {
                assert_eq!(before(&heap, sorted[i], sorted[j]), i < j, "{i} {j}");
            }
        }
        for count in 0..=sorted.len() {
            for step in [1, 2, 4, 5, 7, 8] {
                let mixed: Vec<usize> = (0..sorted.len())
                    .map(|i| i * step % sorted.len())
                    .filter(|i| *i < count)
                    .map(|i| sorted[i])
                    .collect();
                assert_eq!(ascending(&heap, mixed), sorted[..count], "{count} {step}");
            }
        }
    }
}
