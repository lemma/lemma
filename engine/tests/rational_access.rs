#![cfg(feature = "core")]

use lemma_engine::core::math::naturals::{self, Natural};
use lemma_engine::core::math::rationals::{self, Rational};

fn check_fraction(value: Rational, negative: bool, numerator: &[u32], denominator: &[u32]) {
    let parts = rationals::parts(&value);
    let n: &Natural = parts.numerator();
    let d: &Natural = parts.denominator();
    assert_eq!(parts.is_negative(), negative);
    assert_eq!(parts.is_negative(), rationals::is_negative(&value));
    assert_eq!(n.limbs, numerator);
    assert_eq!(d.limbs, denominator);

    let rebuilt = rationals::ratio(parts.is_negative(), n.clone(), d.clone());
    assert!(rationals::same(&rebuilt, &value));
}

#[test]
fn small_fractions_keep_their_reduced_terms() {
    check_fraction(
        rationals::ratio(true, naturals::zero(), naturals::small(7)),
        false,
        &[],
        &[1],
    );
    check_fraction(
        rationals::ratio(false, naturals::one(), naturals::small(3)),
        false,
        &[1],
        &[3],
    );
    check_fraction(
        rationals::ratio(true, naturals::small(10), naturals::small(14)),
        true,
        &[5],
        &[7],
    );
}

#[test]
fn large_fraction_keeps_every_limb_of_both_terms() {
    let power = naturals::power_of_two(130);
    let numerator = naturals::add(&power, &naturals::small(17));
    let denominator = naturals::add(&power, &naturals::small(18));
    let value = rationals::ratio(true, numerator, denominator);
    assert!(matches!(value, Rational::Large(_)));
    check_fraction(value, true, &[17, 0, 0, 0, 4], &[18, 0, 0, 0, 4]);
}
