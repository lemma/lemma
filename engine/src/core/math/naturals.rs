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
fn zeros(count: usize) -> Vec<u32> {
    zeros_into(Vec::new(), count)
}

fn zeros_into(mut limbs: Vec<u32>, count: usize) -> Vec<u32> {
    let mut i = 0;
    while i < count {
        limbs.push(0);
        i += 1;
    }
    limbs
}

/// The first limbs of a number.
fn first(limbs: &[u32], count: usize) -> Vec<u32> {
    first_into(Vec::new(), limbs, count)
}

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

/// A natural number without the zeros at its end.
fn normal(limbs: Vec<u32>) -> Natural {
    direct(try_normal(&mut Direct, limbs))
}

fn direct(result: Result<Natural, Stop>) -> Natural {
    match result {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct arithmetic requires representable limb counts"),
    }
}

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
    normal(pushed(Vec::new(), x))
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
    let count = a.len();
    let (work, carry) = add_scaled(zeros(count), a, factor, 0, count, more);
    normal(pushed(work, carry))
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
fn divide_small(a: &[u32], divisor: u32) -> (Natural, u32) {
    let mut work = first(a, a.len());
    let mut rest = 0;
    let mut i = a.len();
    while i > 0 {
        i -= 1;
        let (quotient, left) = divide_limb(rest, work[i], divisor);
        work[i] = quotient;
        rest = left;
    }
    (normal(work), rest)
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
fn divide_digits(mut work: Vec<u32>, divisor: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let mut offset = work.len() - divisor.len();
    let mut quotient = zeros(offset);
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
fn divide_long(a: &Natural, b: &Natural) -> Division {
    let factor = normalizer(&b.limbs);
    let dividend = scale(&a.limbs, factor, 0);
    let divisor = scale(&b.limbs, factor, 0);
    let (quotient, left) = divide_digits(pushed(dividend.limbs, 0), &divisor.limbs);
    Division {
        quotient: normal(quotient),
        remainder: divide_small(&left, factor).0,
    }
}

/// The quotient and the remainder of two natural numbers, the second not zero.
pub fn divide(a: &Natural, b: &Natural) -> Division {
    if b.limbs.len() == 1 {
        let (quotient, rest) = divide_small(&a.limbs, b.limbs[0]);
        Division {
            quotient,
            remainder: small(rest),
        }
    } else {
        match compare(a, b) {
            Order::Less => Division {
                quotient: zero(),
                remainder: a.clone(),
            },
            Order::Equal => Division {
                quotient: one(),
                remainder: zero(),
            },
            Order::Greater => divide_long(a, b),
        }
    }
}

/// The greatest common divisor of two natural numbers.
pub fn gcd(a: &Natural, b: &Natural) -> Natural {
    let mut x = a.clone();
    let mut y = b.clone();
    while !is_zero(&y) {
        let division = divide(&x, &y);
        x = y;
        y = division.remainder;
    }
    x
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

/// A product within the limit when the exponent has the bit, or the number itself.
fn multiply_when(a: Natural, base: &Natural, set: bool) -> Option<Natural> {
    if set {
        limited(multiply(&a, base))
    } else {
        Some(a)
    }
}

/// The next partial power: the square, times the base when the exponent has the bit.
fn power_step(a: &Natural, base: &Natural, set: bool) -> Option<Natural> {
    match limited(multiply(a, a)) {
        None => None,
        Some(square) => multiply_when(square, base, set),
    }
}

/// Whether a power has bits of the exponent left.
fn goes_on(so_far: &Option<Natural>, i: usize) -> bool {
    so_far.is_some() && i > 0
}

/// A power of natural numbers, or none when it has more than 32768 bits.
pub fn power(base: &Natural, exponent: &Natural) -> Option<Natural> {
    let mut so_far = Some(one());
    let mut i = bit_length(exponent);
    while goes_on(&so_far, i) {
        i -= 1;
        so_far = match so_far {
            None => None,
            Some(a) => power_step(&a, base, bit(exponent, i)),
        };
    }
    so_far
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

/// A power of 2^32.
pub fn unit(count: usize) -> Natural {
    normal(pushed(zeros(count), 1))
}

/// A natural number without its lowest limbs.
pub fn without(a: &Natural, count: usize) -> Natural {
    let mut limbs = Vec::new();
    let mut i = count;
    while i < a.limbs.len() {
        limbs.push(a.limbs[i]);
        i += 1;
    }
    normal(limbs)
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
    multiply(&unit(exponent / 32), &small(two_to(exponent % 32)))
}

/// The difference of two natural numbers, zero when the second is the greater.
pub fn difference(a: &Natural, b: &Natural) -> Natural {
    match compare(a, b) {
        Order::Less => zero(),
        Order::Equal => zero(),
        Order::Greater => subtract(a, b),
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
    normal(pushed(
        pushed(
            pushed(pushed(Vec::new(), low_of(x)), low_of(x / 4294967296)),
            low_of(x / 18446744073709551616),
        ),
        low_of(x / 79228162514264337593543950336),
    ))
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
