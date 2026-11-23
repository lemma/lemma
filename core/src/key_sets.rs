//! Sets of request keys, as ascending lists (`CORE.md` 10.2).

use crate::answers::Key;

/// The order of two keys: by frame, then by parameter.
fn before(a: Key, b: Key) -> bool {
    if a.frame < b.frame {
        true
    } else if a.frame == b.frame {
        a.parameter < b.parameter
    } else {
        false
    }
}

/// Which of two lists gives the next key of their union.
#[derive(Clone, Copy)]
enum From {
    Left,
    Right,
    Both,
}

fn next(a: &[Key], b: &[Key], i: usize, j: usize) -> From {
    if i == a.len() {
        From::Right
    } else if j == b.len() || before(a[i], b[j]) {
        From::Left
    } else if before(b[j], a[i]) {
        From::Right
    } else {
        From::Both
    }
}

fn with(mut all: Vec<Key>, key: Key) -> Vec<Key> {
    all.push(key);
    all
}

/// The set of one key.
pub fn one(key: Key) -> Vec<Key> {
    with(Vec::new(), key)
}

fn more(a: &[Key], b: &[Key], i: usize, j: usize) -> bool {
    i < a.len() || j < b.len()
}

/// The union of two ascending lists, ascending.
pub fn union(a: &[Key], b: &[Key]) -> Vec<Key> {
    let mut all = Vec::new();
    let mut i = 0;
    let mut j = 0;
    while more(a, b, i, j) {
        match next(a, b, i, j) {
            From::Left => {
                all.push(a[i]);
                i += 1;
            }
            From::Right => {
                all.push(b[j]);
                j += 1;
            }
            From::Both => {
                all.push(a[i]);
                i += 1;
                j += 1;
            }
        }
    }
    all
}
