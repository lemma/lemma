//! Decimal presentation of a rational. Neither the integer part nor the
//! fractional part passes through a fixed-width decimal or a float.
use crate::runtime::math::naturals::{self as nat, Natural};
use crate::runtime::value::integer;

// Removing powers of ten leaves exactly the prime factors other than 2 and 5.
fn terminates(mut denominator: Natural) -> bool {
    let base = nat::small(1_000_000_000);
    while !nat::is_one(&denominator) {
        let shared = nat::gcd(&denominator, &base);
        if nat::is_one(&shared) {
            return false;
        }
        denominator = nat::divide(&denominator, &shared).quotient;
    }
    true
}

/// The text that every result shows: all decimals of a number that ends, and
/// otherwise 28 decimals, rounded to the nearest.
pub fn render(negative: bool, numerator: &Natural, denominator: &Natural) -> String {
    let split = nat::divide(numerator, denominator);
    let mut whole = split.quotient;
    let mut rest = split.remainder;
    let mut fraction = Vec::new();
    let ten = nat::small(10);
    while !nat::is_zero(&rest) {
        if fraction.len() == 28 {
            // Unit conversion can leave a common factor in the two magnitudes.
            let reduced = nat::divide(denominator, &nat::gcd(&rest, denominator)).quotient;
            if !terminates(reduced) {
                if nat::at_most(denominator, &nat::double(&rest)) {
                    while fraction.last() == Some(&9) {
                        fraction.pop();
                    }
                    if let Some(last) = fraction.last_mut() {
                        *last += 1;
                    } else {
                        whole = nat::add(&whole, &nat::one());
                    }
                }
                break;
            }
        }
        let digit = nat::divide(&nat::multiply(&rest, &ten), denominator);
        fraction.push(nat::lowest_limb(&digit.quotient) as u8);
        rest = digit.remainder;
    }
    while fraction.last() == Some(&0) {
        fraction.pop();
    }
    let mut out = integer(whole);
    if !fraction.is_empty() {
        out.push('.');
        out.extend(fraction.into_iter().map(|digit| char::from(b'0' + digit)));
    }
    if negative && out != "0" {
        out.insert(0, '-');
    }
    out
}
