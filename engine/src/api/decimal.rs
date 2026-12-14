//! Decimal presentation of a rational. Neither the integer part nor the
//! fractional part passes through a fixed-width decimal or a float.
use lemma_core::math::naturals::{self as nat, Natural};
use std::fmt::Write;

pub(super) fn integer(mut n: Natural) -> String {
    let base = nat::small(1_000_000_000);
    let mut groups = Vec::new();
    while nat::at_most(&base, &n) {
        let split = nat::divide(&n, &base);
        groups.push(nat::lowest_limb(&split.remainder));
        n = split.quotient;
    }
    let mut result = nat::lowest_limb(&n).to_string();
    for group in groups.into_iter().rev() {
        write!(result, "{group:09}").expect("BUG: writing to String cannot fail");
    }
    result
}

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

pub(super) fn render(negative: bool, numerator: &Natural, denominator: &Natural) -> String {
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
