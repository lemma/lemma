//! Natural numbers of any size, for the exact arithmetic of `CORE.md` 8.2.

/// A natural number in base 2^32: the least significant limb first, the last one not zero
/// (`CORE.md` 3.1).
#[derive(Clone)]
pub struct Natural {
    limbs: Vec<u32>,
}

/// How two numbers are ordered (`CORE.md` 8.1).
#[derive(Clone, Copy)]
pub enum Order {
    Less,
    Equal,
    Greater,
}

/// The limb at a position, zero past the end (`CORE.md` 8.2).
fn limb(limbs: &[u32], i: usize) -> u32 {
    if i < limbs.len() {
        limbs[i]
    } else {
        0
    }
}

/// The lowest limb of a number of two limbs (`CORE.md` 8.2).
fn low(x: u64) -> u32 {
    (x % 4294967296) as u32
}

/// A number with one more limb (`CORE.md` 8.2).
fn with(mut limbs: Vec<u32>, last: u32) -> Vec<u32> {
    limbs.push(last);
    limbs
}

/// A number of zero limbs (`CORE.md` 8.2).
fn zeros(count: usize) -> Vec<u32> {
    let mut limbs = Vec::new();
    let mut i = 0;
    while i < count {
        limbs.push(0);
        i += 1;
    }
    limbs
}

/// The first limbs of a number (`CORE.md` 8.2).
fn first(limbs: &[u32], count: usize) -> Vec<u32> {
    let mut copy = Vec::new();
    let mut i = 0;
    while i < count {
        copy.push(limbs[i]);
        i += 1;
    }
    copy
}

/// Whether the limb before a position is zero (`CORE.md` 8.2).
fn ends_in_zero(limbs: &[u32], count: usize) -> bool {
    if count > 0 {
        limbs[count - 1] == 0
    } else {
        false
    }
}

/// How many limbs are left without the zeros at the end (`CORE.md` 8.2).
fn significant(limbs: &[u32]) -> usize {
    let mut count = limbs.len();
    while ends_in_zero(limbs, count) {
        count -= 1;
    }
    count
}

/// A natural number without the zeros at its end (`CORE.md` 8.2).
fn normal(limbs: Vec<u32>) -> Natural {
    let count = significant(&limbs);
    if count == limbs.len() {
        Natural { limbs }
    } else {
        Natural {
            limbs: first(&limbs, count),
        }
    }
}

/// Zero (`CORE.md` 8.2).
pub fn zero() -> Natural {
    Natural { limbs: Vec::new() }
}

/// The number of one limb (`CORE.md` 8.2).
pub fn small(x: u32) -> Natural {
    normal(with(Vec::new(), x))
}

/// One (`CORE.md` 8.2).
pub fn one() -> Natural {
    small(1)
}

/// A machine number as a natural number (`CORE.md` 8.2).
pub fn from_u64(x: u64) -> Natural {
    normal(with(with(Vec::new(), low(x)), low(x / 4294967296)))
}

/// Whether a number is zero (`CORE.md` 8.2).
pub fn is_zero(a: &Natural) -> bool {
    a.limbs.is_empty()
}

/// Whether a number is one (`CORE.md` 8.2).
pub fn is_one(a: &Natural) -> bool {
    if a.limbs.len() == 1 {
        a.limbs[0] == 1
    } else {
        false
    }
}

/// Whether two numbers have the same limb before a position (`CORE.md` 8.1).
fn same_before(a: &[u32], b: &[u32], count: usize) -> bool {
    if count > 0 {
        a[count - 1] == b[count - 1]
    } else {
        false
    }
}

/// How many limbs are left without the equal ones at the end (`CORE.md` 8.1).
fn differing(a: &[u32], b: &[u32]) -> usize {
    let mut count = a.len();
    while same_before(a, b, count) {
        count -= 1;
    }
    count
}

/// The order of two limbs (`CORE.md` 8.1).
fn compare_limbs(a: u32, b: u32) -> Order {
    if a < b {
        Order::Less
    } else if a == b {
        Order::Equal
    } else {
        Order::Greater
    }
}

/// The order of two numbers with as many limbs (`CORE.md` 8.1).
fn compare_same(a: &[u32], b: &[u32]) -> Order {
    let count = differing(a, b);
    if count == 0 {
        Order::Equal
    } else {
        compare_limbs(a[count - 1], b[count - 1])
    }
}

/// The order of two natural numbers (`CORE.md` 8.1).
pub fn compare(a: &Natural, b: &Natural) -> Order {
    if a.limbs.len() < b.limbs.len() {
        Order::Less
    } else if a.limbs.len() == b.limbs.len() {
        compare_same(&a.limbs, &b.limbs)
    } else {
        Order::Greater
    }
}

/// A limb plus a product of two limbs plus a carry: the limb of the sum, and its carry
/// (`CORE.md` 8.2).
fn add_limb(a: u32, factor: u32, b: u32, carry: u32) -> (u32, u32) {
    let sum = a as u64 + factor as u64 * b as u64 + carry as u64;
    (low(sum), low(sum / 4294967296))
}

/// A limb minus a product of two limbs minus a borrow: the limb of the difference, and its
/// borrow (`CORE.md` 8.2).
fn subtract_limb(a: u32, factor: u32, b: u32, borrow: u32) -> (u32, u32) {
    let product = factor as u64 * b as u64 + borrow as u64;
    let difference = a as u64 + 18446744069414584320 - product;
    (low(difference), low(4294967295 - difference / 4294967296))
}

/// Two limbs divided by one, the first less than it: the quotient and the remainder
/// (`CORE.md` 8.2).
fn divide_limb(high: u32, a: u32, divisor: u32) -> (u32, u32) {
    let part = high as u64 * 4294967296 + a as u64;
    (low(part / divisor as u64), low(part % divisor as u64))
}

/// Adds a multiple of a number, and a carry, to the limbs from an offset on, and gives what
/// carries out of them (`CORE.md` 8.2).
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
/// borrowed past them (`CORE.md` 8.2).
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

/// A multiple of a number and a limb more (`CORE.md` 8.2).
fn scale(a: &[u32], factor: u32, more: u32) -> Natural {
    let count = a.len();
    let (work, carry) = add_scaled(zeros(count), a, factor, 0, count, more);
    normal(with(work, carry))
}

/// The sum of two numbers, the first with at least as many limbs (`CORE.md` 8.2).
fn add_shorter(a: &Natural, b: &Natural) -> Natural {
    let count = a.limbs.len();
    let (work, carry) = add_scaled(a.limbs.clone(), &b.limbs, 1, 0, count, 0);
    normal(with(work, carry))
}

/// The sum of two natural numbers (`CORE.md` 8.2).
pub fn add(a: &Natural, b: &Natural) -> Natural {
    if a.limbs.len() < b.limbs.len() {
        add_shorter(b, a)
    } else {
        add_shorter(a, b)
    }
}

/// Twice a natural number (`CORE.md` 8.2).
pub fn double(a: &Natural) -> Natural {
    scale(&a.limbs, 2, 0)
}

/// The difference of two natural numbers, the second not the greater (`CORE.md` 8.2).
pub fn subtract(a: &Natural, b: &Natural) -> Natural {
    let count = a.limbs.len();
    normal(subtract_scaled(a.limbs.clone(), &b.limbs, 1, 0, count).0)
}

/// The product of two natural numbers (`CORE.md` 8.2).
pub fn multiply(a: &Natural, b: &Natural) -> Natural {
    normal(product(&a.limbs, &b.limbs))
}

/// The limbs of a product (`CORE.md` 8.2).
fn product(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut sum = zeros(b.len());
    let mut i = 0;
    while i < a.len() {
        let (work, carry) = add_scaled(sum, b, a[i], i, b.len(), 0);
        sum = with(work, carry);
        i += 1;
    }
    sum
}

/// A quotient and a remainder (`CORE.md` 8.2).
pub struct Division {
    pub quotient: Natural,
    pub remainder: Natural,
}

/// Divides a number by one limb (`CORE.md` 8.2).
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
/// the highest limb of the divisor (`CORE.md` 8.2).
fn estimate(work: &[u32], top: u32, position: usize) -> u32 {
    let part = work[position] as u64 * 4294967296 + work[position - 1] as u64;
    let digit = part / top as u64;
    if digit > 4294967295 {
        4294967295
    } else {
        low(digit)
    }
}

/// Lowers a digit of a quotient that is too large (`CORE.md` 8.2).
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

/// The digit of a quotient at an offset, and what is left to divide (`CORE.md` 8.2).
fn divide_digit(work: Vec<u32>, divisor: &[u32], offset: usize) -> (Vec<u32>, u32) {
    let count = divisor.len();
    let digit = estimate(&work, divisor[count - 1], offset + count);
    let (left, borrow) = subtract_scaled(work, divisor, digit, offset, count + 1);
    correct(left, divisor, offset, digit, borrow)
}

/// The digits of a quotient, and the remainder (`CORE.md` 8.2).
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

/// A factor that makes the highest limb of a divisor at least half the base (`CORE.md` 8.2).
fn normalizer(divisor: &[u32]) -> u32 {
    low(4294967296 / (divisor[divisor.len() - 1] as u64 + 1))
}

/// Divides two numbers after scaling both, which keeps the quotient (`CORE.md` 8.2).
fn divide_long(a: &Natural, b: &Natural) -> Division {
    let factor = normalizer(&b.limbs);
    let dividend = scale(&a.limbs, factor, 0);
    let divisor = scale(&b.limbs, factor, 0);
    let (quotient, left) = divide_digits(with(dividend.limbs, 0), &divisor.limbs);
    Division {
        quotient: normal(quotient),
        remainder: divide_small(&left, factor).0,
    }
}

/// The quotient and the remainder of two natural numbers, the second not zero
/// (`CORE.md` 8.2).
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

/// The greatest common divisor of two natural numbers (`CORE.md` 8.2).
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

/// The number of bits of a limb (`CORE.md` 8.2).
fn limb_bits(mut x: u32) -> usize {
    let mut count = 0;
    while x > 0 {
        x /= 2;
        count += 1;
    }
    count
}

/// The number of bits of a natural number (`CORE.md` 8.2).
pub fn bit_length(a: &Natural) -> usize {
    let count = a.limbs.len();
    if count == 0 {
        0
    } else {
        (count - 1) * 32 + limb_bits(a.limbs[count - 1])
    }
}

/// A limb without its lowest bits (`CORE.md` 8.2).
fn shifted(mut x: u32, count: usize) -> u32 {
    let mut i = 0;
    while i < count {
        x /= 2;
        i += 1;
    }
    x
}

/// Whether a bit of a natural number is set (`CORE.md` 8.2).
pub fn bit(a: &Natural, i: usize) -> bool {
    if i / 32 < a.limbs.len() {
        shifted(a.limbs[i / 32], i % 32) % 2 == 1
    } else {
        false
    }
}

/// The natural number of the decimal digits, the most significant first (`CORE.md` 8.2).
pub fn from_decimal(digits: &[u8]) -> Natural {
    let mut a = zero();
    let mut i = 0;
    while i < digits.len() {
        a = scale(&a.limbs, 10, digits[i] as u32);
        i += 1;
    }
    a
}

/// Whether a natural number has at most 32768 bits (`CORE.md` 8.2).
pub fn within(a: &Natural) -> bool {
    a.limbs.len() <= 1024
}

/// A natural number within the limit, or none (`CORE.md` 8.2).
fn limited(a: Natural) -> Option<Natural> {
    if within(&a) {
        Some(a)
    } else {
        None
    }
}

/// A product within the limit when the exponent has the bit, or the number itself
/// (`CORE.md` 8.2).
fn multiply_when(a: Natural, base: &Natural, set: bool) -> Option<Natural> {
    if set {
        limited(multiply(&a, base))
    } else {
        Some(a)
    }
}

/// The next partial power: the square, times the base when the exponent has the bit
/// (`CORE.md` 8.2).
fn power_step(a: &Natural, base: &Natural, set: bool) -> Option<Natural> {
    match limited(multiply(a, a)) {
        None => None,
        Some(square) => multiply_when(square, base, set),
    }
}

/// Whether a power has bits of the exponent left (`CORE.md` 8.2).
fn goes_on(so_far: &Option<Natural>, i: usize) -> bool {
    so_far.is_some() && i > 0
}

/// A power of natural numbers, or none when it has more than 32768 bits (`CORE.md` 8.2).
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

/// The number of limbs of a natural number (`CORE.md` 8.3).
pub fn limb_count(a: &Natural) -> usize {
    a.limbs.len()
}

/// The lowest limb of a natural number (`CORE.md` 8.3).
pub fn lowest_limb(a: &Natural) -> u32 {
    limb(&a.limbs, 0)
}

/// The number that the two lowest limbs of a natural number are (`CORE.md` 8.4).
pub fn low_u64(a: &Natural) -> u64 {
    limb(&a.limbs, 0) as u64 + limb(&a.limbs, 1) as u64 * 4294967296
}

/// A power of 2^32 (`CORE.md` 8.3).
pub fn unit(count: usize) -> Natural {
    normal(with(zeros(count), 1))
}

/// A natural number without its lowest limbs (`CORE.md` 8.3).
pub fn without(a: &Natural, count: usize) -> Natural {
    let mut limbs = Vec::new();
    let mut i = count;
    while i < a.limbs.len() {
        limbs.push(a.limbs[i]);
        i += 1;
    }
    normal(limbs)
}

/// A power of two of less than 32 bits (`CORE.md` 8.3).
fn two_to(exponent: usize) -> u32 {
    let mut x = 1;
    let mut i = 0;
    while i < exponent {
        x *= 2;
        i += 1;
    }
    x
}

/// A power of two (`CORE.md` 8.3).
pub fn power_of_two(exponent: usize) -> Natural {
    multiply(&unit(exponent / 32), &small(two_to(exponent % 32)))
}

/// The difference of two natural numbers, zero when the second is the greater
/// (`CORE.md` 8.3).
pub fn difference(a: &Natural, b: &Natural) -> Natural {
    match compare(a, b) {
        Order::Less => zero(),
        Order::Equal => zero(),
        Order::Greater => subtract(a, b),
    }
}

/// Whether a natural number is at most another (`CORE.md` 8.3).
pub fn at_most(a: &Natural, b: &Natural) -> bool {
    match compare(a, b) {
        Order::Less => true,
        Order::Equal => true,
        Order::Greater => false,
    }
}

/// Whether two natural numbers are equal (`CORE.md` 8.3).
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
