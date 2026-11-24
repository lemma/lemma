//! Roots of natural numbers, for the approximate functions of `CORE.md` 8.3.

use crate::math::naturals;
use crate::math::naturals::Natural;

/// The mean of a number and a quotient by it, rounded down (`CORE.md` 8.3).
fn nearer(a: &Natural, x: &Natural) -> Natural {
    half(&naturals::add(x, &naturals::divide(a, x).quotient))
}

/// Half a natural number, rounded down (`CORE.md` 8.3).
fn half(a: &Natural) -> Natural {
    naturals::divide(a, &naturals::small(2)).quotient
}

/// A number that is not less than the square root, next to one that is not either
/// (`CORE.md` 8.3).
struct Guess {
    current: Natural,
    next: Natural,
}

/// A guess and the one after it (`CORE.md` 8.3).
fn guess(a: &Natural, current: Natural) -> Guess {
    let next = nearer(a, &current);
    Guess { current, next }
}

/// Whether the guess after a guess is less (`CORE.md` 8.3).
fn improves(x: &Guess) -> bool {
    !naturals::at_most(&x.current, &x.next)
}

/// The square root of a natural number that is not zero, rounded down (`CORE.md` 8.3).
fn positive_square_root(a: &Natural) -> Natural {
    let start = naturals::power_of_two(naturals::bit_length(a) / 2 + 1);
    let mut x = guess(a, start);
    while improves(&x) {
        x = guess(a, x.next);
    }
    x.current
}

/// The square root of a natural number, rounded down (`CORE.md` 8.3).
pub fn square_root(a: &Natural) -> Natural {
    if naturals::is_zero(a) {
        naturals::zero()
    } else {
        positive_square_root(a)
    }
}

/// The square root of a natural number, when it is one (`CORE.md` 8.3).
pub fn exact_square_root(a: &Natural) -> Option<Natural> {
    let root = square_root(a);
    if naturals::same(&naturals::multiply(&root, &root), a) {
        Some(root)
    } else {
        None
    }
}

/// Whether a power of a number is at most another, which is within the limit of exact
/// arithmetic (`CORE.md` 8.3).
fn power_at_most(x: &Natural, exponent: &Natural, a: &Natural) -> bool {
    match naturals::power(x, exponent) {
        None => false,
        Some(power) => naturals::at_most(&power, a),
    }
}

/// Two numbers with a root between them: not the first, not above the second
/// (`CORE.md` 8.3).
struct Bracket {
    lower: Natural,
    upper: Natural,
}

/// The half of a bracket with a root (`CORE.md` 8.3).
fn halved(x: Bracket, a: &Natural, exponent: &Natural) -> Bracket {
    let middle = half(&naturals::add(&x.lower, &x.upper));
    if power_at_most(&middle, exponent, a) {
        Bracket {
            lower: middle,
            upper: x.upper,
        }
    } else {
        Bracket {
            lower: x.lower,
            upper: middle,
        }
    }
}

/// Whether there is a number between the ends of a bracket (`CORE.md` 8.3).
fn is_wide(x: &Bracket) -> bool {
    !naturals::at_most(&x.upper, &naturals::add(&x.lower, &naturals::one()))
}

/// The root of a natural number that is not zero, rounded down, for a root below the number of
/// bits (`CORE.md` 8.3).
fn bisected(a: &Natural, exponent: &Natural) -> Natural {
    let bits = naturals::bit_length(a) / naturals::lowest_limb(exponent) as usize + 1;
    let mut x = Bracket {
        lower: naturals::one(),
        upper: naturals::power_of_two(bits),
    };
    while is_wide(&x) {
        x = halved(x, a, exponent);
    }
    x.lower
}

/// A number when its power is another (`CORE.md` 8.3).
fn when_power(root: Natural, exponent: &Natural, a: &Natural) -> Option<Natural> {
    match naturals::power(&root, exponent) {
        None => None,
        Some(power) => {
            if naturals::same(&power, a) {
                Some(root)
            } else {
                None
            }
        }
    }
}

/// Whether an exponent is below the number of bits of a number (`CORE.md` 8.3).
fn is_below_bits(exponent: &Natural, a: &Natural) -> bool {
    if naturals::limb_count(exponent) == 1 {
        (naturals::lowest_limb(exponent) as usize) < naturals::bit_length(a)
    } else {
        false
    }
}

/// The root of a natural number that is not zero, when it is a natural number
/// (`CORE.md` 8.3).
pub fn exact_root(a: &Natural, exponent: &Natural) -> Option<Natural> {
    if naturals::is_one(a) {
        Some(naturals::one())
    } else if is_below_bits(exponent, a) {
        when_power(bisected(a, exponent), exponent, a)
    } else {
        None
    }
}
