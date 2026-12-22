//! Natural numbers of any size, for the exact arithmetic of `Fits` and `exact` in
//! `engine/verification/lean/Specification/Ir/Primitives.lean`.

use crate::eval::storage::Stop;
use crate::math::orders::{compare_words, Order};
use crate::math::vectors::pushed;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;

/// A natural number in base 2^32: the least significant limb first, the last one not zero.
#[derive(Clone)]
pub struct Natural {
    pub limbs: Vec<u32>,
}

/// The limb at a position, zero past the end.
fn limb(limbs: &[u32], i: usize) -> u32 {
    if i < limbs.len() {
        limbs[i]
    } else {
        0
    }
}

/// The lowest limb of a number of two limbs.
fn low(x: u64) -> u32 {
    (x % 4294967296) as u32
}

/// A number of zero limbs.
fn zeros_into(mut limbs: Vec<u32>, count: usize) -> Vec<u32> {
    let mut i = 0;
    while i < count {
        limbs.push(0);
        i += 1;
    }
    limbs
}

/// Copy the first limbs into a buffer with space for the result.
fn first_into(mut copy: Vec<u32>, limbs: &[u32], count: usize) -> Vec<u32> {
    let mut i = 0;
    while i < count {
        copy.push(limbs[i]);
        i += 1;
    }
    copy
}

/// Whether the limb before a position is zero.
fn ends_in_zero(limbs: &[u32], count: usize) -> bool {
    if count > 0 {
        limbs[count - 1] == 0
    } else {
        false
    }
}

/// How many limbs are left without the zeros at the end.
fn significant(limbs: &[u32]) -> usize {
    let mut count = limbs.len();
    while ends_in_zero(limbs, count) {
        count -= 1;
    }
    count
}

fn direct(result: Result<Natural, Stop>) -> Natural {
    match result {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct arithmetic requires representable limb counts"),
    }
}

/// A natural number without the zeros at its end.
fn try_normal<M: TableBuffer<u32>>(host: &mut M, limbs: Vec<u32>) -> Result<Natural, Stop> {
    let count = significant(&limbs);
    if count == limbs.len() {
        Ok(Natural { limbs })
    } else {
        let copy = host.fresh(count)?;
        Ok(Natural {
            limbs: first_into(copy, &limbs, count),
        })
    }
}

/// Zero.
pub fn zero() -> Natural {
    Natural { limbs: Vec::new() }
}

/// The number of one limb.
pub fn small(x: u32) -> Natural {
    direct(try_small(&mut Direct, x))
}

pub(crate) fn try_small<M: TableBuffer<u32>>(host: &mut M, x: u32) -> Result<Natural, Stop> {
    if x == 0 {
        return Ok(zero());
    }
    Ok(Natural {
        limbs: pushed(host.fresh(1)?, x),
    })
}

/// One.
pub fn one() -> Natural {
    small(1)
}

/// A machine number as a natural number.
pub fn from_u64(x: u64) -> Natural {
    direct(try_from_u64(&mut Direct, x))
}

pub(crate) fn try_from_u64<M: TableBuffer<u32>>(host: &mut M, x: u64) -> Result<Natural, Stop> {
    let work = host.fresh(2)?;
    try_normal(host, pushed(pushed(work, low(x)), low(x / 4294967296)))
}

/// Copy an already normalized magnitude from the heap.
pub(crate) fn try_copy<M: TableBuffer<u32>>(host: &mut M, limbs: &[u32]) -> Result<Natural, Stop> {
    Ok(Natural {
        limbs: first_into(host.fresh(limbs.len())?, limbs, limbs.len()),
    })
}

/// Whether a number is zero.
pub fn is_zero(a: &Natural) -> bool {
    a.limbs.is_empty()
}

/// Whether a number is one.
pub fn is_one(a: &Natural) -> bool {
    if a.limbs.len() == 1 {
        a.limbs[0] == 1
    } else {
        false
    }
}

/// Whether two numbers have the same limb before a position.
fn same_before(a: &[u32], b: &[u32], count: usize) -> bool {
    if count > 0 {
        a[count - 1] == b[count - 1]
    } else {
        false
    }
}

/// How many limbs are left without the equal ones at the end.
fn differing(a: &[u32], b: &[u32]) -> usize {
    let mut count = a.len();
    while same_before(a, b, count) {
        count -= 1;
    }
    count
}

/// The order of two numbers with as many limbs.
fn compare_same(a: &[u32], b: &[u32]) -> Order {
    let count = differing(a, b);
    if count == 0 {
        Order::Equal
    } else {
        compare_words(a[count - 1], b[count - 1])
    }
}

/// The order of two natural numbers.
pub fn compare(a: &Natural, b: &Natural) -> Order {
    if a.limbs.len() < b.limbs.len() {
        Order::Less
    } else if a.limbs.len() == b.limbs.len() {
        compare_same(&a.limbs, &b.limbs)
    } else {
        Order::Greater
    }
}

/// A limb plus a product of two limbs plus a carry: the limb of the sum, and its carry.
fn add_limb(a: u32, factor: u32, b: u32, carry: u32) -> (u32, u32) {
    let sum = a as u64 + factor as u64 * b as u64 + carry as u64;
    (low(sum), low(sum / 4294967296))
}

/// A limb minus a product of two limbs minus a borrow: the limb of the difference, and its
/// borrow.
fn subtract_limb(a: u32, factor: u32, b: u32, borrow: u32) -> (u32, u32) {
    let product = factor as u64 * b as u64 + borrow as u64;
    let difference = a as u64 + 18446744069414584320 - product;
    (low(difference), low(4294967295 - difference / 4294967296))
}

/// Two limbs divided by one, the first less than it: the quotient and the remainder.
fn divide_limb(high: u32, a: u32, divisor: u32) -> (u32, u32) {
    let part = high as u64 * 4294967296 + a as u64;
    (low(part / divisor as u64), low(part % divisor as u64))
}

/// Adds a multiple of a number, and a carry, to the limbs from an offset on, and gives what
/// carries out of them.
fn add_scaled(
    mut work: Vec<u32>,
    other: &[u32],
    factor: u32,
    offset: usize,
    count: usize,
    start: u32,
) -> (Vec<u32>, u32) {
    let mut carry = start;
    let mut i = 0;
    while i < count {
        let (sum, next) = add_limb(work[offset + i], factor, limb(other, i), carry);
        work[offset + i] = sum;
        carry = next;
        i += 1;
    }
    (work, carry)
}

/// Subtracts a multiple of a number from the limbs from an offset on, and gives what is
/// borrowed past them.
fn subtract_scaled(
    mut work: Vec<u32>,
    other: &[u32],
    factor: u32,
    offset: usize,
    count: usize,
) -> (Vec<u32>, u32) {
    let mut borrow = 0;
    let mut i = 0;
    while i < count {
        let (difference, next) = subtract_limb(work[offset + i], factor, limb(other, i), borrow);
        work[offset + i] = difference;
        borrow = next;
        i += 1;
    }
    (work, borrow)
}

/// A multiple of a number and a limb more.
fn scale(a: &[u32], factor: u32, more: u32) -> Natural {
    direct(try_scale(&mut Direct, a, factor, more))
}

pub(crate) fn try_scale<M: TableBuffer<u32>>(
    host: &mut M,
    a: &[u32],
    factor: u32,
    more: u32,
) -> Result<Natural, Stop> {
    let count = a.len();
    let capacity = match count.checked_add(1) {
        Some(n) => n,
        None => return Err(Stop::Index),
    };
    let work = scale_into(host.fresh(capacity)?, a, factor, more);
    try_normal(host, work)
}

/// The complete product including the high carry limb.
fn scale_into(buffer: Vec<u32>, a: &[u32], factor: u32, more: u32) -> Vec<u32> {
    let count = a.len();
    let work = zeros_into(buffer, count);
    let (work, carry) = add_scaled(work, a, factor, 0, count, more);
    pushed(work, carry)
}

/// The sum of two numbers, the first with at least as many limbs.
fn add_shorter<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
    b: &Natural,
) -> Result<Natural, Stop> {
    let count = a.limbs.len();
    let capacity = match count.checked_add(1) {
        Some(n) => n,
        None => return Err(Stop::Index),
    };
    let copy = first_into(host.fresh(capacity)?, &a.limbs, count);
    let (work, carry) = add_scaled(copy, &b.limbs, 1, 0, count, 0);
    try_normal(host, pushed(work, carry))
}

/// The sum of two natural numbers.
pub fn add(a: &Natural, b: &Natural) -> Natural {
    direct(try_add(&mut Direct, a, b))
}

pub(crate) fn try_add<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
    b: &Natural,
) -> Result<Natural, Stop> {
    if a.limbs.len() < b.limbs.len() {
        add_shorter(host, b, a)
    } else {
        add_shorter(host, a, b)
    }
}

/// Twice a natural number.
pub fn double(a: &Natural) -> Natural {
    scale(&a.limbs, 2, 0)
}

/// The difference of two natural numbers, the second not the greater.
pub fn subtract(a: &Natural, b: &Natural) -> Natural {
    direct(try_subtract(&mut Direct, a, b))
}

pub(crate) fn try_subtract<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
    b: &Natural,
) -> Result<Natural, Stop> {
    let count = a.limbs.len();
    let copy = first_into(host.fresh(count)?, &a.limbs, count);
    try_normal(host, subtract_scaled(copy, &b.limbs, 1, 0, count).0)
}

/// The product of two natural numbers.
pub fn multiply(a: &Natural, b: &Natural) -> Natural {
    direct(try_multiply(&mut Direct, a, b))
}

pub(crate) fn try_multiply<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
    b: &Natural,
) -> Result<Natural, Stop> {
    let capacity = match a.limbs.len().checked_add(b.limbs.len()) {
        Some(n) => n,
        None => return Err(Stop::Index),
    };
    let work = host.fresh(capacity)?;
    try_normal(host, product(work, &a.limbs, &b.limbs))
}

/// The limbs of a product.
fn product(work: Vec<u32>, a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut sum = zeros_into(work, b.len());
    let mut i = 0;
    while i < a.len() {
        let (work, carry) = add_scaled(sum, b, a[i], i, b.len(), 0);
        sum = pushed(work, carry);
        i += 1;
    }
    sum
}

/// A quotient and a remainder.
pub struct Division {
    pub quotient: Natural,
    pub remainder: Natural,
}

/// Divides a number by one limb.
fn try_divide_small<M: TableBuffer<u32>>(
    host: &mut M,
    a: &[u32],
    divisor: u32,
) -> Result<(Natural, u32), Stop> {
    let mut work = first_into(host.fresh(a.len())?, a, a.len());
    let mut rest = 0;
    let mut i = a.len();
    while i > 0 {
        i -= 1;
        let (quotient, left) = divide_limb(rest, work[i], divisor);
        work[i] = quotient;
        rest = left;
    }
    Ok((try_normal(host, work)?, rest))
}

/// A digit of a quotient, or a digit too large: the two highest limbs of what is divided, by
/// the highest limb of the divisor.
fn estimate(work: &[u32], top: u32, position: usize) -> u32 {
    let part = work[position] as u64 * 4294967296 + work[position - 1] as u64;
    let digit = part / top as u64;
    if digit > 4294967295 {
        4294967295
    } else {
        low(digit)
    }
}

/// Lowers a digit of a quotient that is too large.
fn correct(
    mut work: Vec<u32>,
    divisor: &[u32],
    offset: usize,
    mut digit: u32,
    mut borrow: u32,
) -> (Vec<u32>, u32) {
    let count = divisor.len() + 1;
    while borrow > 0 {
        let (next, carry) = add_scaled(work, divisor, 1, offset, count, 0);
        work = next;
        digit -= 1;
        borrow -= carry;
    }
    (work, digit)
}

/// The digit of a quotient at an offset, and what is left to divide.
fn divide_digit(work: Vec<u32>, divisor: &[u32], offset: usize) -> (Vec<u32>, u32) {
    let count = divisor.len();
    let digit = estimate(&work, divisor[count - 1], offset + count);
    let (left, borrow) = subtract_scaled(work, divisor, digit, offset, count + 1);
    correct(left, divisor, offset, digit, borrow)
}

/// The digits of a quotient, and the remainder.
fn divide_digits(
    mut work: Vec<u32>,
    divisor: &[u32],
    buffer: Vec<u32>,
    mut offset: usize,
) -> (Vec<u32>, Vec<u32>) {
    let mut quotient = zeros_into(buffer, offset);
    while offset > 0 {
        offset -= 1;
        let (left, digit) = divide_digit(work, divisor, offset);
        work = left;
        quotient[offset] = digit;
    }
    (quotient, work)
}

/// A factor that makes the highest limb of a divisor at least half the base.
fn normalizer(divisor: &[u32]) -> u32 {
    low(4294967296 / (divisor[divisor.len() - 1] as u64 + 1))
}

/// Divides two numbers after scaling both, which keeps the quotient.
fn try_divide_long<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
    b: &Natural,
) -> Result<Division, Stop> {
    let factor = normalizer(&b.limbs);
    // Keep the carry and the leading zero in the same buffer as the dividend.
    let capacity = match a.limbs.len().checked_add(2) {
        Some(n) => n,
        None => return Err(Stop::Index),
    };
    let scaled = scale_into(host.fresh(capacity)?, &a.limbs, factor, 0);
    let dividend = pushed(scaled, 0);
    let divisor = try_scale(host, &b.limbs, factor, 0)?;
    let offset = dividend.len() - divisor.limbs.len();
    let (quotient, left) = divide_digits(dividend, &divisor.limbs, host.fresh(offset)?, offset);
    Ok(Division {
        quotient: try_normal(host, quotient)?,
        remainder: try_divide_small(host, &left, factor)?.0,
    })
}

/// The quotient and the remainder of two natural numbers, the second not zero.
pub fn divide(a: &Natural, b: &Natural) -> Division {
    match try_divide(&mut Direct, a, b) {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct division requires representable limb counts"),
    }
}

pub(crate) fn try_divide<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
    b: &Natural,
) -> Result<Division, Stop> {
    if b.limbs.len() == 1 {
        let (quotient, rest) = try_divide_small(host, &a.limbs, b.limbs[0])?;
        Ok(Division {
            quotient,
            remainder: try_small(host, rest)?,
        })
    } else {
        match compare(a, b) {
            Order::Less => Ok(Division {
                quotient: zero(),
                remainder: try_copy(host, &a.limbs)?,
            }),
            Order::Equal => Ok(Division {
                quotient: try_small(host, 1)?,
                remainder: zero(),
            }),
            Order::Greater => try_divide_long(host, a, b),
        }
    }
}

/// The greatest common divisor of two natural numbers.
pub fn gcd(a: &Natural, b: &Natural) -> Natural {
    direct(try_gcd(&mut Direct, a, b))
}

pub(crate) fn try_gcd<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
    b: &Natural,
) -> Result<Natural, Stop> {
    let mut x = try_copy(host, &a.limbs)?;
    let mut y = try_copy(host, &b.limbs)?;
    while !is_zero(&y) {
        let division = try_divide(host, &x, &y)?;
        x = y;
        y = division.remainder;
    }
    Ok(x)
}

/// The number of bits of a limb.
fn limb_bits(mut x: u32) -> usize {
    let mut count = 0;
    while x > 0 {
        x /= 2;
        count += 1;
    }
    count
}

/// The number of bits of a natural number.
pub fn bit_length(a: &Natural) -> usize {
    let count = a.limbs.len();
    if count == 0 {
        0
    } else {
        (count - 1) * 32 + limb_bits(a.limbs[count - 1])
    }
}

/// A limb without its lowest bits.
fn shifted(mut x: u32, count: usize) -> u32 {
    let mut i = 0;
    while i < count {
        x /= 2;
        i += 1;
    }
    x
}

/// Whether a bit of a natural number is set.
pub fn bit(a: &Natural, i: usize) -> bool {
    if i / 32 < a.limbs.len() {
        shifted(a.limbs[i / 32], i % 32) % 2 == 1
    } else {
        false
    }
}

/// The natural number of the decimal digits, the most significant first.
pub fn from_decimal(digits: &[u8]) -> Natural {
    let mut a = zero();
    let mut i = 0;
    while i < digits.len() {
        a = scale(&a.limbs, 10, digits[i] as u32);
        i += 1;
    }
    a
}

/// Whether a natural number has at most 32768 bits.
pub fn within(a: &Natural) -> bool {
    a.limbs.len() <= 1024
}

/// A natural number within the limit, or none.
fn limited(a: Natural) -> Option<Natural> {
    if within(&a) {
        Some(a)
    } else {
        None
    }
}

/// Square the current power and multiply by the base for a set bit.
/// Neither intermediate may exceed the exact magnitude limit.
fn power_step<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
    base: &Natural,
    set: bool,
) -> Result<Option<Natural>, Stop> {
    let square = limited(try_multiply(host, a, a)?);
    match square {
        Some(q) if set => Ok(limited(try_multiply(host, &q, base)?)),
        _ => Ok(square),
    }
}

/// Whether a power has bits of the exponent left.
fn goes_on(so_far: &Option<Natural>, i: usize) -> bool {
    so_far.is_some() && i > 0
}

/// A power of natural numbers, or none when it has more than 32768 bits.
pub fn power(base: &Natural, exponent: &Natural) -> Option<Natural> {
    match try_power(&mut Direct, base, exponent) {
        Ok(value) => value,
        Err(_) => panic!("BUG: a partial power fits the product of two exact magnitudes"),
    }
}

pub(crate) fn try_power<M: TableBuffer<u32>>(
    host: &mut M,
    base: &Natural,
    exponent: &Natural,
) -> Result<Option<Natural>, Stop> {
    let mut so_far = Some(try_small(host, 1)?);
    let mut i = bit_length(exponent);
    loop {
        if !goes_on(&so_far, i) {
            return Ok(so_far);
        }
        i -= 1;
        so_far = match so_far {
            None => None,
            Some(a) => power_step(host, &a, base, bit(exponent, i))?,
        };
    }
}

/// The number of limbs of a natural number.
pub fn limb_count(a: &Natural) -> usize {
    a.limbs.len()
}

/// The lowest limb of a natural number.
pub fn lowest_limb(a: &Natural) -> u32 {
    limb(&a.limbs, 0)
}

/// The number that the two lowest limbs of a natural number are.
pub fn low_u64(a: &Natural) -> u64 {
    limb(&a.limbs, 0) as u64 + limb(&a.limbs, 1) as u64 * 4294967296
}

/// Store a nonzero digit above exactly count low zero limbs.
fn shifted_digit<M: TableBuffer<u32>>(
    host: &mut M,
    count: usize,
    digit: u32,
) -> Result<Natural, Stop> {
    let capacity = match count.checked_add(1) {
        Some(n) => n,
        None => return Err(Stop::Index),
    };
    let work = host.fresh(capacity)?;
    Ok(Natural {
        limbs: pushed(zeros_into(work, count), digit),
    })
}

/// A power of 2^32.
pub fn unit(count: usize) -> Natural {
    direct(try_unit(&mut Direct, count))
}

pub(crate) fn try_unit<M: TableBuffer<u32>>(host: &mut M, count: usize) -> Result<Natural, Stop> {
    shifted_digit(host, count, 1)
}

/// A natural number without its lowest limbs.
pub fn without(a: &Natural, count: usize) -> Natural {
    direct(try_without(&mut Direct, a, count))
}

pub(crate) fn try_without<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
    count: usize,
) -> Result<Natural, Stop> {
    if count >= a.limbs.len() {
        return Ok(zero());
    }
    let remaining = a.limbs.len() - count;
    let work = host.fresh(remaining)?;
    try_normal(host, first_into(work, &a.limbs[count..], remaining))
}

/// A power of two of less than 32 bits.
fn two_to(exponent: usize) -> u32 {
    let mut x = 1;
    let mut i = 0;
    while i < exponent {
        x *= 2;
        i += 1;
    }
    x
}

/// A power of two.
pub fn power_of_two(exponent: usize) -> Natural {
    direct(try_power_of_two(&mut Direct, exponent))
}

pub(crate) fn try_power_of_two<M: TableBuffer<u32>>(
    host: &mut M,
    exponent: usize,
) -> Result<Natural, Stop> {
    shifted_digit(host, exponent / 32, two_to(exponent % 32))
}

/// The difference of two natural numbers, zero when the second is the greater.
pub fn difference(a: &Natural, b: &Natural) -> Natural {
    direct(try_difference(&mut Direct, a, b))
}

pub(crate) fn try_difference<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
    b: &Natural,
) -> Result<Natural, Stop> {
    match compare(a, b) {
        Order::Less => Ok(zero()),
        Order::Equal => Ok(zero()),
        Order::Greater => try_subtract(host, a, b),
    }
}

/// Whether a natural number is at most another.
pub fn at_most(a: &Natural, b: &Natural) -> bool {
    match compare(a, b) {
        Order::Less => true,
        Order::Equal => true,
        Order::Greater => false,
    }
}

/// Whether two natural numbers are equal.
pub fn same(a: &Natural, b: &Natural) -> bool {
    match compare(a, b) {
        Order::Less => false,
        Order::Equal => true,
        Order::Greater => false,
    }
}

/// No limb at the end is zero.
pub fn is_trimmed(a: &Natural) -> bool {
    if a.limbs.is_empty() {
        true
    } else {
        a.limbs[a.limbs.len() - 1] != 0
    }
}

/// The lowest limb of a machine number of four limbs.
fn low_of(x: u128) -> u32 {
    (x % 4294967296) as u32
}

/// A machine number of four limbs as a natural number.
pub fn from_u128(x: u128) -> Natural {
    direct(try_from_u128(&mut Direct, x))
}

pub(crate) fn try_from_u128<M: TableBuffer<u32>>(host: &mut M, x: u128) -> Result<Natural, Stop> {
    let work = host.fresh(4)?;
    try_normal(host, digits(work, x))
}

/// The low half occupies four limbs, even when its high digits are zero.
pub(crate) fn try_from_halves<M: TableBuffer<u32>>(
    host: &mut M,
    low: u128,
    high: u128,
) -> Result<Natural, Stop> {
    let work = digits(host.fresh(8)?, low);
    try_normal(host, digits(work, high))
}

fn digits(work: Vec<u32>, x: u128) -> Vec<u32> {
    pushed(
        pushed(
            pushed(pushed(work, low_of(x)), low_of(x / 4294967296)),
            low_of(x / 18446744073709551616),
        ),
        low_of(x / 79228162514264337593543950336),
    )
}

/// Whether a natural number is below 2^127.
pub fn below_top(a: &Natural) -> bool {
    if a.limbs.len() < 4 {
        true
    } else if a.limbs.len() == 4 {
        a.limbs[3] < 2147483648
    } else {
        false
    }
}

/// A natural number of at most four limbs as a machine number.
pub fn to_u128(a: &Natural) -> u128 {
    limb(&a.limbs, 0) as u128
        + limb(&a.limbs, 1) as u128 * 4294967296
        + limb(&a.limbs, 2) as u128 * 18446744073709551616
        + limb(&a.limbs, 3) as u128 * 79228162514264337593543950336
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::storage::Reservations;

    fn check(
        requests: &[usize],
        expected: &[u32],
        run: impl Fn(&mut Reservations) -> Result<Natural, Stop>,
    ) {
        for grants in 0..=requests.len() {
            let mut host = Reservations {
                sizes: vec![13],
                grants: grants + 1,
            };
            let result = run(&mut host);
            assert_eq!(host.sizes[0], 13);
            assert_eq!(
                host.sizes[1..],
                requests[..(grants + 1).min(requests.len())]
            );
            if grants < requests.len() {
                assert!(matches!(result, Err(Stop::Refused)));
            } else {
                assert_eq!(result.unwrap().limbs, expected);
            }
        }
    }

    #[test]
    fn shifted_digits_and_high_limbs_request_only_their_destination() {
        check(&[1], &[1], |h| try_unit(h, 0));
        check(&[3], &[0, 0, 1], |h| try_unit(h, 2));
        check(&[1], &[1 << 31], |h| try_power_of_two(h, 31));
        check(&[2], &[0, 1], |h| try_power_of_two(h, 32));
        check(&[3], &[0, 0, 2], |h| try_power_of_two(h, 65));
        let n = unit(3);
        check(&[2], &[0, 1], |h| try_without(h, &n, 2));
        check(&[], &[], |h| try_without(h, &n, 4));
        check(&[], &[], |h| try_without(h, &n, usize::MAX));
        let one = one();
        check(&[], &[], |h| try_difference(h, &n, &n));
        check(&[], &[], |h| try_difference(h, &one, &n));
        check(&[4, 3], &[u32::MAX; 3], |h| try_difference(h, &n, &one));
        let mut host = Reservations {
            sizes: vec![13],
            grants: 2,
        };
        assert!(matches!(try_unit(&mut host, usize::MAX), Err(Stop::Index)));
        assert_eq!(host.sizes, [13]);
    }

    #[test]
    fn digit_and_carry_buffers_preserve_the_callers_grants() {
        check(&[], &[], |h| try_small(h, 0));
        check(&[1], &[u32::MAX], |h| try_small(h, u32::MAX));
        check(&[1], &[23], |h| try_scale(h, &[], 2, 23));
        check(&[2, 1], &[29], |h| try_scale(h, &[13], 2, 3));
        check(&[2], &[0, 1], |h| try_scale(h, &[u32::MAX], 1, 1));
    }

    #[test]
    fn short_division_checks_the_copy_and_the_trimmed_quotient() {
        for (input, divisor, expected, remainder, requests) in [
            (&[][..], 3, &[][..], 0, &[][..]),
            (&[2], 3, &[], 2, &[1]),
            (&[0, 1], 3, &[1431655765], 1, &[2, 1]),
            (&[7, 3], 2, &[2147483651, 1], 1, &[2]),
        ] {
            check(requests, expected, |h| {
                let (quotient, rest) = try_divide_small(h, input, divisor)?;
                assert_eq!(rest, remainder);
                Ok(quotient)
            });
        }
    }

    #[test]
    fn division_checks_the_carry_digit_and_both_normalizations() {
        let dividend = from_u64((7 << 32) + 5);
        let divisor = from_u64(1 << 32);
        check(&[4, 3, 2, 2, 1, 4, 1], &[7], |host| {
            let result = try_divide(host, &dividend, &divisor)?;
            assert_eq!(result.remainder.limbs, [5]);
            Ok(result.quotient)
        });
        check(&[2], &[0, 1], |host| {
            let result = try_divide(host, &divisor, &dividend)?;
            assert!(is_zero(&result.quotient));
            Ok(result.remainder)
        });
        check(&[1], &[1], |host| {
            let result = try_divide(host, &divisor, &divisor)?;
            assert!(is_zero(&result.remainder));
            Ok(result.quotient)
        });
    }

    #[test]
    fn reduction_keeps_the_grants_of_every_previous_division() {
        let dividend = from_u64((7 << 32) + 5);
        let divisor = from_u64(1 << 32);
        check(&[2, 2, 4, 3, 2, 2, 1, 4, 1, 2, 1, 1, 1], &[1], |host| {
            try_gcd(host, &dividend, &divisor)
        });
        check(&[2], &[7, 7], |host| {
            try_gcd(host, &from_u64((7 << 32) + 7), &zero())
        });
    }

    #[test]
    fn arithmetic_checks_every_work_and_normalisation_buffer() {
        let lo = small(u32::MAX);
        let hi = from_u64(1 << 32);
        let one = one();
        check(&[2, 1], &[1], |h| try_from_u64(h, 1));
        check(&[2], &[], |h| try_from_u64(h, 0));
        check(&[2], &[0, 1], |h| try_add(h, &lo, &one));
        check(&[3, 2], &[1, 1], |h| try_add(h, &one, &hi));
        check(&[2, 1], &[u32::MAX], |h| try_subtract(h, &hi, &one));
        check(&[2], &[], |h| try_subtract(h, &hi, &hi));
        check(&[], &[], |h| try_subtract(h, &zero(), &zero()));
        check(&[3, 2], &[0, u32::MAX], |h| try_multiply(h, &lo, &hi));
        check(&[2], &[1, u32::MAX - 1], |h| try_multiply(h, &lo, &lo));
    }
}
