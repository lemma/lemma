//! Roots of natural numbers, for the approximate functions of `approximate` in
//! `engine/verification/lean/Specification/Ir/Primitives.lean`.

use crate::eval::storage::Stop;
use crate::math::naturals;
use crate::math::naturals::Natural;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;

/// The mean of a number and a quotient by it, rounded down.
fn nearer<M: TableBuffer<u32>>(host: &mut M, a: &Natural, x: &Natural) -> Result<Natural, Stop> {
    let division = naturals::try_divide(host, a, x)?;
    let sum = naturals::try_add(host, x, &division.quotient)?;
    half(host, &sum)
}

/// Half a natural number, rounded down.
fn half<M: TableBuffer<u32>>(host: &mut M, a: &Natural) -> Result<Natural, Stop> {
    let two = naturals::try_small(host, 2)?;
    Ok(naturals::try_divide(host, a, &two)?.quotient)
}

/// A number that is not less than the square root, next to one that is not either.
struct Guess {
    current: Natural,
    next: Natural,
}

/// A guess and the one after it.
fn guess<M: TableBuffer<u32>>(host: &mut M, a: &Natural, current: Natural) -> Result<Guess, Stop> {
    let next = nearer(host, a, &current)?;
    Ok(Guess { current, next })
}

/// Whether the guess after a guess is less.
fn improves(x: &Guess) -> bool {
    !naturals::at_most(&x.current, &x.next)
}

/// The square root of a natural number that is not zero, rounded down.
fn positive_square_root<M: TableBuffer<u32>>(host: &mut M, a: &Natural) -> Result<Natural, Stop> {
    let start = naturals::try_power_of_two(host, naturals::bit_length(a) / 2 + 1)?;
    let mut x = guess(host, a, start)?;
    while improves(&x) {
        x = guess(host, a, x.next)?;
    }
    Ok(x.current)
}

/// The square root of a natural number, rounded down.
pub fn square_root(a: &Natural) -> Natural {
    match try_square_root(&mut Direct, a) {
        Ok(root) => root,
        Err(_) => panic!("BUG: root calculation requires representable limb counts"),
    }
}

pub(crate) fn try_square_root<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
) -> Result<Natural, Stop> {
    if naturals::is_zero(a) {
        Ok(naturals::zero())
    } else {
        positive_square_root(host, a)
    }
}

/// The square root of a natural number, when it is one.
pub fn exact_square_root(a: &Natural) -> Option<Natural> {
    match try_exact_square_root(&mut Direct, a) {
        Ok(root) => root,
        Err(_) => panic!("BUG: root calculation requires representable limb counts"),
    }
}

pub(crate) fn try_exact_square_root<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
) -> Result<Option<Natural>, Stop> {
    let root = try_square_root(host, a)?;
    let square = naturals::try_multiply(host, &root, &root)?;
    if naturals::same(&square, a) {
        Ok(Some(root))
    } else {
        Ok(None)
    }
}

/// Whether a power of a number is at most another, which is within the limit of exact
/// arithmetic.
fn power_at_most<M: TableBuffer<u32>>(
    host: &mut M,
    x: &Natural,
    exponent: &Natural,
    a: &Natural,
) -> Result<bool, Stop> {
    match naturals::try_power(host, x, exponent)? {
        None => Ok(false),
        Some(power) => Ok(naturals::at_most(&power, a)),
    }
}

/// Two numbers with a root between them: not the first, not above the second.
struct Bracket {
    lower: Natural,
    upper: Natural,
}

/// The half of a bracket with a root.
fn halved<M: TableBuffer<u32>>(
    host: &mut M,
    x: Bracket,
    a: &Natural,
    exponent: &Natural,
) -> Result<Bracket, Stop> {
    let sum = naturals::try_add(host, &x.lower, &x.upper)?;
    let middle = half(host, &sum)?;
    if power_at_most(host, &middle, exponent, a)? {
        Ok(Bracket {
            lower: middle,
            upper: x.upper,
        })
    } else {
        Ok(Bracket {
            lower: x.lower,
            upper: middle,
        })
    }
}

/// Whether there is a number between the ends of a bracket.
fn is_wide<M: TableBuffer<u32>>(host: &mut M, x: &Bracket) -> Result<bool, Stop> {
    let one = naturals::try_small(host, 1)?;
    let next = naturals::try_add(host, &x.lower, &one)?;
    Ok(!naturals::at_most(&x.upper, &next))
}

/// Test the width once per bracket, before deciding whether to halve it.
fn tested<M: TableBuffer<u32>>(host: &mut M, x: Bracket) -> Result<(Bracket, bool), Stop> {
    let wide = is_wide(host, &x)?;
    Ok((x, wide))
}

fn bisect_step<M: TableBuffer<u32>>(
    host: &mut M,
    x: Bracket,
    a: &Natural,
    exponent: &Natural,
) -> Result<(Bracket, bool), Stop> {
    let next = halved(host, x, a, exponent)?;
    tested(host, next)
}

/// The root of a natural number that is not zero, rounded down, for a root below the number of
/// bits.
fn bisected<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
    exponent: &Natural,
) -> Result<Natural, Stop> {
    let bits = naturals::bit_length(a) / naturals::lowest_limb(exponent) as usize + 1;
    let start = Bracket {
        lower: naturals::try_small(host, 1)?,
        upper: naturals::try_power_of_two(host, bits)?,
    };
    let mut x = tested(host, start)?;
    while x.1 {
        x = bisect_step(host, x.0, a, exponent)?;
    }
    Ok(x.0.lower)
}

/// A number when its power is another.
fn when_power<M: TableBuffer<u32>>(
    host: &mut M,
    root: Natural,
    exponent: &Natural,
    a: &Natural,
) -> Result<Option<Natural>, Stop> {
    match naturals::try_power(host, &root, exponent)? {
        None => Ok(None),
        Some(power) => {
            if naturals::same(&power, a) {
                Ok(Some(root))
            } else {
                Ok(None)
            }
        }
    }
}

/// Whether an exponent is below the number of bits of a number.
fn is_below_bits(exponent: &Natural, a: &Natural) -> bool {
    if naturals::limb_count(exponent) == 1 {
        (naturals::lowest_limb(exponent) as usize) < naturals::bit_length(a)
    } else {
        false
    }
}

/// The root of a natural number that is not zero, when it is a natural number.
pub fn exact_root(a: &Natural, exponent: &Natural) -> Option<Natural> {
    match try_exact_root(&mut Direct, a, exponent) {
        Ok(root) => root,
        Err(_) => panic!("BUG: root calculation requires representable limb counts"),
    }
}

pub(crate) fn try_exact_root<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
    exponent: &Natural,
) -> Result<Option<Natural>, Stop> {
    if naturals::is_one(a) {
        Ok(Some(naturals::try_small(host, 1)?))
    } else if is_below_bits(exponent, a) {
        let root = bisected(host, a, exponent)?;
        when_power(host, root, exponent, a)
    } else {
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::storage::Reservations;

    fn check(
        expected: Option<u32>,
        run: impl Fn(&mut Reservations) -> Result<Option<Natural>, Stop>,
    ) {
        let root = Reservations::check_prefixes(run);
        assert_eq!(
            root.map(|n| n.limbs),
            expected.map(|n| naturals::small(n).limbs)
        );
    }

    #[test]
    fn square_root_stops_at_each_refusal_including_the_final_square() {
        for (n, floor, exact) in [(0, 0, Some(0)), (80, 8, None), (81, 9, Some(9))] {
            let a = naturals::small(n);
            check(Some(floor), |host| try_square_root(host, &a).map(Some));
            check(exact, |host| try_exact_square_root(host, &a));
        }
    }

    #[test]
    fn bisection_propagates_refusals_from_both_search_and_power_check() {
        for (n, exponent, root) in [
            (125, 3, Some(5)),
            (126, 3, None),
            (1, 13, Some(1)),
            (7, 17, None),
        ] {
            let a = naturals::small(n);
            let e = naturals::small(exponent);
            check(root, |host| try_exact_root(host, &a, &e));
        }
    }
}
