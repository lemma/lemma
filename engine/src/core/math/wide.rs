//! Natural numbers below 2^256 in two halves, for the intermediate results of the arithmetic on
//! small rational numbers (`rationals.rs`): a product of two numbers below 2^127, and a sum of two
//! such products, are below 2^255. Nothing here allocates.

use crate::math::orders::{is_greater, is_less, Order};

/// 2^64.
const HALF: u128 = 18446744073709551616;

/// 2^127.
pub const TOP: u128 = 170141183460469231731687303715884105728;

/// 2^128 - 1.
const ALL: u128 = 340282366920938463463374607431768211455;

/// A natural number below 2^256: `high * 2^128 + low`.
#[derive(Clone, Copy)]
pub struct Wide {
    pub high: u128,
    pub low: u128,
}

/// A number below 2^128.
pub fn from_u128(x: u128) -> Wide {
    Wide { high: 0, low: x }
}

/// Whether a number is zero.
pub fn is_zero(a: Wide) -> bool {
    a.high == 0 && a.low == 0
}

/// Whether a number is one.
pub fn is_one(a: Wide) -> bool {
    a.high == 0 && a.low == 1
}

/// Whether a number is below 2^127.
pub fn below_top(a: Wide) -> bool {
    a.high == 0 && a.low < TOP
}

fn is_even(a: Wide) -> bool {
    a.low % 2 != 1
}

/// The product of two numbers below 2^128, from the products of their halves.
pub fn product(a: u128, b: u128) -> Wide {
    let a_low = a % HALF;
    let a_high = a / HALF;
    let b_low = b % HALF;
    let b_high = b / HALF;
    let low_low = a_low * b_low;
    let low_high = a_low * b_high;
    let high_low = a_high * b_low;
    let middle = low_low / HALF + low_high % HALF + high_low % HALF;
    Wide {
        high: a_high * b_high + low_high / HALF + high_low / HALF + middle / HALF,
        low: low_low % HALF + middle % HALF * HALF,
    }
}

/// The sum of two numbers whose sum is below 2^256.
pub fn add(a: Wide, b: Wide) -> Wide {
    let room = ALL - a.low;
    if b.low <= room {
        Wide {
            high: a.high + b.high,
            low: a.low + b.low,
        }
    } else {
        Wide {
            high: a.high + b.high + 1,
            low: b.low - room - 1,
        }
    }
}

/// The difference of two numbers, the second not the greater.
pub fn subtract(a: Wide, b: Wide) -> Wide {
    if a.low >= b.low {
        Wide {
            high: a.high - b.high,
            low: a.low - b.low,
        }
    } else {
        Wide {
            high: a.high - b.high - 1,
            low: ALL - b.low + a.low + 1,
        }
    }
}

fn compare_halves(a: u128, b: u128) -> Order {
    if a < b {
        Order::Less
    } else if a == b {
        Order::Equal
    } else {
        Order::Greater
    }
}

/// The order of two numbers.
pub fn compare(a: Wide, b: Wide) -> Order {
    match compare_halves(a.high, b.high) {
        Order::Less => Order::Less,
        Order::Equal => compare_halves(a.low, b.low),
        Order::Greater => Order::Greater,
    }
}

/// Half of a number, rounded down.
fn half(a: Wide) -> Wide {
    Wide {
        high: a.high / 2,
        low: a.low / 2 + a.high % 2 * TOP,
    }
}

/// Twice a number below 2^255, plus a bit.
pub fn doubled(a: Wide, bit: u128) -> Wide {
    Wide {
        high: a.high * 2 + a.low / TOP,
        low: a.low % TOP * 2 + bit,
    }
}

/// The highest bit of a number.
fn top_bit(a: Wide) -> u128 {
    a.high / TOP
}

/// A number without its highest bit.
fn without_top(a: Wide) -> Wide {
    Wide {
        high: a.high % TOP,
        low: a.low,
    }
}

/// A quotient and a remainder.
pub struct Division {
    pub quotient: Wide,
    pub remainder: Wide,
}

/// The division of the bits of a number one at a time, the highest first, by a divisor that is
/// not zero and is below 2^255.
fn divide_bits(a: Wide, b: Wide) -> Division {
    let mut work = a;
    let mut quotient = from_u128(0);
    let mut rest = from_u128(0);
    let mut i: u32 = 0;
    while i < 256 {
        rest = doubled(rest, top_bit(work));
        work = doubled(without_top(work), 0);
        if is_less(compare(rest, b)) {
            quotient = doubled(quotient, 0);
        } else {
            rest = subtract(rest, b);
            quotient = doubled(quotient, 1);
        }
        i += 1;
    }
    Division {
        quotient,
        remainder: rest,
    }
}

/// The quotient and the remainder of two numbers, the second not zero and below 2^255.
pub fn divide(a: Wide, b: Wide) -> Division {
    if a.high == 0 && b.high == 0 {
        Division {
            quotient: from_u128(a.low / b.low),
            remainder: from_u128(a.low % b.low),
        }
    } else {
        divide_bits(a, b)
    }
}

/// A number that is not zero without its factors two.
fn odd_part(a: Wide) -> Wide {
    let mut x = a;
    while is_even(x) {
        x = half(x);
    }
    x
}

/// A number times a power of two, below 2^256.
fn times_two_to(a: Wide, count: u32) -> Wide {
    let mut x = a;
    let mut i = count;
    while i > 0 {
        x = doubled(x, 0);
        i -= 1;
    }
    x
}

/// The greatest common divisor of two odd numbers and a number that is odd or zero: Stein's
/// algorithm, by subtraction of the lesser from the greater.
fn gcd_odd(a: Wide, b: Wide) -> Wide {
    let mut x = a;
    let mut y = b;
    while !is_zero(y) {
        let odd = odd_part(y);
        let (less, greater) = if is_greater(compare(x, odd)) {
            (odd, x)
        } else {
            (x, odd)
        };
        x = less;
        y = subtract(greater, less);
    }
    x
}

/// The greatest common divisor of two numbers, a binary gcd.
pub fn gcd(a: Wide, b: Wide) -> Wide {
    if is_zero(a) {
        b
    } else if is_zero(b) {
        a
    } else {
        let mut x = a;
        let mut y = b;
        let mut twos = 0;
        while is_even(x) && is_even(y) {
            x = half(x);
            y = half(y);
            twos += 1;
        }
        times_two_to(gcd_odd(odd_part(x), y), twos)
    }
}
