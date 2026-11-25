//! Loops that check or find something at every number below a count.

/// Something holds of every number below a count.
pub fn all<F: Fn(usize) -> bool>(count: usize, holds: F) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < count && all {
        all = holds(i);
        i += 1;
    }
    all
}

/// Something holds of some number below a count.
pub fn any<F: Fn(usize) -> bool>(count: usize, holds: F) -> bool {
    let mut any = false;
    let mut i = 0;
    while i < count && !any {
        any = holds(i);
        i += 1;
    }
    any
}

/// What is found at the first number below a count where anything is.
pub fn find_first<T, F: Fn(usize) -> Option<T>>(count: usize, look: F) -> Option<T> {
    let mut found = None;
    let mut i = 0;
    while i < count && found.is_none() {
        found = look(i);
        i += 1;
    }
    found
}
