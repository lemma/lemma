//! Exact arithmetic in a single square-root basis.
//!
//! A failed combination leaves the expression unreduced. In particular,
//! a product can exceed the coefficient budget before cancellation.

use super::naturals::Natural;
use super::rationals::{self, Exact, Parts, Rational};

/// The value constant + coefficient × √radicand, with nonnegative radicand.
/// These coefficients are not a canonical identity for hashing.
#[derive(Clone)]
pub struct Quadratic {
    pub constant: Rational,
    pub coefficient: Rational,
    pub(crate) radicand: Rational,
}

pub fn radicand(x: &Quadratic) -> &Rational {
    &x.radicand
}

pub fn root(d: Rational) -> Option<Quadratic> {
    if rationals::is_negative(&d) {
        None
    } else {
        Some(Quadratic {
            constant: rationals::zero(),
            coefficient: rationals::one(),
            radicand: d,
        })
    }
}

/// Lift a rational into the basis used by the other operand.
pub fn rational(value: Rational, basis: &Quadratic) -> Quadratic {
    Quadratic {
        constant: value,
        coefficient: rationals::zero(),
        radicand: basis.radicand.clone(),
    }
}

fn combine(d: Rational, constant: Exact, coefficient: Exact) -> Option<Quadratic> {
    match (constant, coefficient) {
        (Exact::Value(a), Exact::Value(b)) => Some(Quadratic {
            constant: a,
            coefficient: b,
            radicand: d,
        }),
        _ => None,
    }
}

pub fn add(x: Quadratic, y: &Quadratic) -> Option<Quadratic> {
    if rationals::same(&x.radicand, &y.radicand) {
        combine(
            x.radicand,
            rationals::add(&x.constant, &y.constant),
            rationals::add(&x.coefficient, &y.coefficient),
        )
    } else {
        None
    }
}

pub fn subtract(x: Quadratic, y: &Quadratic) -> Option<Quadratic> {
    if rationals::same(&x.radicand, &y.radicand) {
        combine(
            x.radicand,
            rationals::subtract(&x.constant, &y.constant),
            rationals::subtract(&x.coefficient, &y.coefficient),
        )
    } else {
        None
    }
}

fn sum(x: Exact, y: Exact) -> Exact {
    match (x, y) {
        (Exact::Value(a), Exact::Value(b)) => rationals::add(&a, &b),
        _ => Exact::TooLarge,
    }
}

fn scale(x: Exact, d: &Rational) -> Exact {
    match x {
        Exact::Value(a) => rationals::multiply(&a, d),
        Exact::TooLarge => Exact::TooLarge,
    }
}

pub fn multiply(x: Quadratic, y: &Quadratic) -> Option<Quadratic> {
    if rationals::same(&x.radicand, &y.radicand) {
        let term = scale(
            rationals::multiply(&x.coefficient, &y.coefficient),
            &x.radicand,
        );
        combine(
            x.radicand,
            sum(rationals::multiply(&x.constant, &y.constant), term),
            sum(
                rationals::multiply(&x.constant, &y.coefficient),
                rationals::multiply(&x.coefficient, &y.constant),
            ),
        )
    } else {
        None
    }
}

/// Cancel a common nonzero factor before forming products with the conjugate.
fn proportional(x: &Quadratic, y: &Quadratic) -> Option<Rational> {
    if rationals::is_zero(&y.coefficient) {
        return None;
    }
    let q = available!(rational_value(rationals::divide(
        &x.coefficient,
        &y.coefficient
    )));
    let constant = available!(rational_value(rationals::multiply(&q, &y.constant)));
    if !rationals::same(&constant, &x.constant) {
        return None;
    }
    if rationals::is_zero(&y.constant) {
        if rationals::is_zero(&y.radicand) {
            None
        } else {
            Some(q)
        }
    } else {
        match square_root(&y.radicand) {
            SquareRoot::Radical(_) => Some(q),
            SquareRoot::Rational(root) => {
                // A rational root can cancel the constant. An oversized ratio
                // cannot equal the representable root.
                let opposite = rationals::negate(&y.constant);
                match rationals::divide(&opposite, &y.coefficient) {
                    Exact::Value(ratio) if rationals::same(&ratio, &root) => None,
                    _ => Some(q),
                }
            }
            SquareRoot::OutsideDomain => None,
        }
    }
}

pub fn divide(x: Quadratic, y: &Quadratic) -> Option<Quadratic> {
    if !rationals::same(&x.radicand, &y.radicand) {
        return None;
    }
    if let Some(q) = proportional(&x, y) {
        return Some(rational(q, y));
    }
    divide_by_conjugate(x, y)
}

fn divide_by_conjugate(x: Quadratic, y: &Quadratic) -> Option<Quadratic> {
    let conjugate = Quadratic {
        constant: y.constant.clone(),
        coefficient: rationals::negate(&y.coefficient),
        radicand: y.radicand.clone(),
    };
    let norm = available!(multiply(y.clone(), &conjugate));
    if rationals::is_zero(&norm.constant) {
        return None;
    }
    let numerator = available!(multiply(x, &conjugate));
    combine(
        numerator.radicand,
        rationals::divide(&numerator.constant, &norm.constant),
        rationals::divide(&numerator.coefficient, &norm.constant),
    )
}

/// For opposite signs, compare squared magnitudes. Insufficient workspace
/// leaves the comparison undecided.
pub fn nonnegative(x: &Quadratic) -> Option<bool> {
    let c = rationals::is_negative(&x.constant);
    let k = rationals::is_negative(&x.coefficient);
    if c == k {
        return Some(!c);
    }
    let lhs = rationals::multiply(&x.constant, &x.constant);
    let rhs = scale(
        rationals::multiply(&x.coefficient, &x.coefficient),
        &x.radicand,
    );
    match (lhs, rhs) {
        (Exact::Value(a), Exact::Value(b)) => {
            let order = rationals::compare(&a, &b);
            if k {
                Some(!super::orders::is_less(order))
            } else {
                Some(!super::orders::is_greater(order))
            }
        }
        _ => None,
    }
}

fn basis_le(x: &Quadratic, y: Quadratic) -> Option<bool> {
    match subtract(y, x) {
        Some(difference) => nonnegative(&difference),
        None => None,
    }
}

/// The exact principal square root of a rational input.
pub enum SquareRoot {
    Rational(Rational),
    /// The nonnegative radicand in lowest terms, with at least one nonsquare part.
    Radical(Parts),
    OutsideDomain,
}

fn square_root_of(a: Parts, above: Option<Natural>, below: Option<Natural>) -> SquareRoot {
    match (above, below) {
        (Some(n), Some(d)) => SquareRoot::Rational(rationals::ratio(false, n, d)),
        _ => SquareRoot::Radical(a),
    }
}

/// Classify before requesting any decimal digits.
pub fn square_root(a: &Rational) -> SquareRoot {
    if rationals::is_negative(a) {
        SquareRoot::OutsideDomain
    } else {
        let p = rationals::parts(a);
        let above = super::roots::exact_square_root(&p.numerator);
        let below = super::roots::exact_square_root(&p.denominator);
        square_root_of(p, above, below)
    }
}

/// Express x using the other operand's radicand without rounding.
pub fn rebase(x: Quadratic, basis: &Quadratic) -> Option<Quadratic> {
    if rationals::same(&x.radicand, &basis.radicand) {
        return Some(x);
    }
    if rationals::is_zero(&x.coefficient) || rationals::is_zero(&x.radicand) {
        return Some(rational(x.constant, basis));
    }
    if rationals::is_zero(&basis.radicand) {
        return None;
    }
    let ratio = match rationals::divide(&x.radicand, &basis.radicand) {
        Exact::Value(r) => r,
        Exact::TooLarge => return None,
    };
    match square_root(&ratio) {
        SquareRoot::OutsideDomain => panic!("BUG: a ratio of nonnegative radicands is nonnegative"),
        SquareRoot::Radical(_) => None,
        SquareRoot::Rational(k) => combine(
            basis.radicand.clone(),
            Exact::Value(x.constant),
            rationals::multiply(&x.coefficient, &k),
        ),
    }
}

/// Compare u with the radical term of y after their signs are known.
fn squared_le(u: Quadratic, y: &Quadratic, negative: bool) -> Option<bool> {
    let rhs = scale(
        rationals::multiply(&y.coefficient, &y.coefficient),
        &y.radicand,
    );
    let square = match rhs {
        Exact::TooLarge => return None,
        Exact::Value(r) => rational(r, &u),
    };
    match multiply(u.clone(), &u) {
        None => None,
        Some(lhs) => {
            if negative {
                basis_le(&square, lhs)
            } else {
                basis_le(&lhs, square)
            }
        }
    }
}

/// Isolate the right radical before squaring. Opposite signs settle the
/// comparison even if the squares would exceed the coefficient budget.
fn across(x: &Quadratic, y: Quadratic) -> Option<bool> {
    let shift = rational(y.constant.clone(), x);
    match subtract(x.clone(), &shift) {
        None => None,
        Some(u) => {
            let negative = rationals::is_negative(&y.coefficient);
            match basis_le(&u, rational(rationals::zero(), &u)) {
                None => None,
                Some(nonpositive) => {
                    if nonpositive != negative {
                        Some(nonpositive)
                    } else {
                        squared_le(u, &y, negative)
                    }
                }
            }
        }
    }
}

pub fn less_or_equal(x: &Quadratic, y: Quadratic) -> Option<bool> {
    if rationals::same(&x.radicand, &y.radicand) {
        basis_le(x, y)
    } else {
        across(x, y)
    }
}

pub(crate) fn rational_value(result: Exact) -> Option<Rational> {
    match result {
        Exact::Value(q) => Some(q),
        Exact::TooLarge => None,
    }
}

/// The floor of the absolute radical term, calculated without decimal rounding.
fn term_floor(x: &Quadratic) -> Rational {
    use super::naturals;
    let k = rationals::parts(&x.coefficient);
    let d = rationals::parts(&x.radicand);
    let n = naturals::multiply(
        &naturals::multiply(&k.numerator, &k.numerator),
        &d.numerator,
    );
    let m = naturals::multiply(
        &naturals::multiply(&k.denominator, &k.denominator),
        &d.denominator,
    );
    rationals::whole(
        false,
        super::roots::square_root(&naturals::divide(&n, &m).quotient),
    )
}

/// Round an irrational value in units of a positive step. A half-step tie is
/// impossible because both boundaries are rational.
pub(crate) fn rounded(
    x: &Quadratic,
    step: &Rational,
    mode: super::rationals::Rounding,
) -> Option<Rational> {
    use super::rationals::Rounding;
    let scaled = available!(combine(
        x.radicand.clone(),
        rationals::divide(&x.constant, step),
        rationals::divide(&x.coefficient, step),
    ));
    let unit = rationals::one();
    let a = rationals::floor_integer(&scaled.constant);
    let b = term_floor(&scaled);
    let lower = if rationals::is_negative(&scaled.coefficient) {
        available!(rational_value(rationals::subtract(
            &available!(rational_value(rationals::subtract(&a, &b))),
            &unit,
        )))
    } else {
        available!(rational_value(rationals::add(&a, &b)))
    };
    let next = available!(rational_value(rationals::add(&lower, &unit)));
    let floor = if available!(less_or_equal(
        &rational(next.clone(), &scaled),
        scaled.clone()
    )) {
        next
    } else {
        lower
    };
    let up = match mode {
        Rounding::Down => false,
        Rounding::Up => true,
        Rounding::Nearest => {
            let half = available!(rational_value(rationals::divide(
                &unit,
                &rationals::from_i64(2)
            )));
            let mid = available!(rational_value(rationals::add(&floor, &half)));
            available!(less_or_equal(&rational(mid, &scaled), scaled))
        }
    };
    let n = if up {
        available!(rational_value(rationals::add(&floor, &unit)))
    } else {
        floor
    };
    rational_value(rationals::multiply(&n, step))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::math::naturals;
    use rationals::{from_i64, is_zero, same};

    fn reconstruct(d: Rational, offset: Rational) {
        let first = root(d.clone()).unwrap();
        let shift = rational(offset, &first);
        let x = add(first, &shift).unwrap();
        let y = root(d.clone()).unwrap();
        let difference = subtract(x, &shift).unwrap();
        let result = multiply(difference, &y).unwrap();
        assert!(same(&result.constant, &d));
        assert!(is_zero(&result.coefficient));
    }

    #[test]
    fn exact_reconstruction() {
        reconstruct(from_i64(2), from_i64(2));
        reconstruct(from_i64(0), from_i64(-3));
        reconstruct(
            rationals::ratio(false, naturals::small(11), naturals::small(7)),
            rationals::ratio(true, naturals::small(1), naturals::small(3)),
        );
        let limit = rationals::whole(false, naturals::power_of_two(32767));
        assert!(rationals::fits(&limit));
        reconstruct(limit.clone(), limit);
    }

    #[test]
    fn conjugate_product_cancels_the_radical() {
        let x = root(from_i64(2)).unwrap();
        let y = root(from_i64(2)).unwrap();
        let plus = add(rational(from_i64(3), &x), &x).unwrap();
        let minus = subtract(rational(from_i64(3), &y), &y).unwrap();
        let result = multiply(plus, &minus).unwrap();
        assert!(same(&result.constant, &from_i64(7)));
        assert!(is_zero(&result.coefficient));
    }

    #[test]
    fn proportional_division_cancels_before_conjugate_products() {
        let root = root(from_i64(2)).unwrap();
        let mixed = add(root.clone(), &rational(from_i64(1), &root)).unwrap();
        let large = rationals::whole(false, naturals::power_of_two(32767));
        for divisor in [root, mixed] {
            for n in [large.clone(), rationals::negate(&large), from_i64(0)] {
                let product = multiply(rational(n.clone(), &divisor), &divisor).unwrap();
                let result = divide(product, &divisor).unwrap();
                assert!(same(&result.constant, &n));
                assert!(is_zero(&result.coefficient));
            }
        }
    }

    #[test]
    fn cancellation_requires_a_nonzero_divisor_in_the_same_basis() {
        let zero = root(from_i64(0)).unwrap();
        assert!(divide(zero.clone(), &zero).is_none());
        let square = root(from_i64(4)).unwrap();
        let difference = subtract(square.clone(), &rational(from_i64(2), &square)).unwrap();
        assert!(divide(difference.clone(), &difference).is_none());
        let sum = add(square.clone(), &rational(from_i64(2), &square)).unwrap();
        let recovered = divide(sum.clone(), &sum).unwrap();
        assert!(same(&recovered.constant, &from_i64(1)));
        assert!(is_zero(&recovered.coefficient));
        let two = root(from_i64(2)).unwrap();
        assert!(divide(root(from_i64(3)).unwrap(), &two).is_none());
        let mixed = add(two.clone(), &rational(from_i64(1), &two)).unwrap();
        let quotient = divide(mixed, &two).unwrap();
        assert!(same(&quotient.constant, &from_i64(1)));
        assert!(same(
            &quotient.coefficient,
            &rationals::ratio(false, naturals::small(1), naturals::small(2))
        ));
    }

    #[test]
    fn principal_root_preserves_rational_and_irrational_fractions() {
        let q = rationals::ratio(false, naturals::small(25), naturals::small(49));
        let SquareRoot::Rational(r) = square_root(&q) else {
            panic!("25/49 is a rational square");
        };
        assert!(same(
            &r,
            &rationals::ratio(false, naturals::small(5), naturals::small(7))
        ));
        assert!(matches!(
            square_root(&from_i64(-1)),
            SquareRoot::OutsideDomain
        ));
        assert!(matches!(square_root(&from_i64(0)), SquareRoot::Rational(z) if is_zero(&z)));
        for (n, d) in [(2, 1), (1, 2), (2, 3), (9, 2)] {
            let input = rationals::ratio(false, naturals::small(n), naturals::small(d));
            let SquareRoot::Radical(parts) = square_root(&input) else {
                panic!("a nonsquare in lowest terms requires its exact radicand");
            };
            assert!(!parts.is_negative());
            assert!(naturals::same(parts.numerator(), &naturals::small(n)));
            assert!(naturals::same(parts.denominator(), &naturals::small(d)));
        }
    }

    #[test]
    fn tiny_radical_survives_a_zero_preview() {
        let denominator = naturals::power_of_two(32767);
        let input = rationals::ratio(false, naturals::one(), denominator.clone());
        let SquareRoot::Radical(parts) = square_root(&input) else {
            panic!("an odd power of two is not a square");
        };
        assert!(naturals::same(parts.denominator(), &denominator));
        assert!(matches!(
            crate::math::approximate::sqrt(&input),
            crate::math::approximate::Approximation::Value(z) if is_zero(&z)
        ));
    }

    #[test]
    fn negative_roots_and_unavailable_reductions() {
        assert!(root(from_i64(-1)).is_none());
        let y = root(from_i64(3)).unwrap();
        assert!(add(root(from_i64(2)).unwrap(), &y).is_none());
        assert!(subtract(root(from_i64(2)).unwrap(), &y).is_none());
        assert!(multiply(root(from_i64(2)).unwrap(), &y).is_none());
        let large = rational(rationals::whole(false, naturals::power_of_two(32767)), &y);
        assert!(multiply(large, &rational(from_i64(2), &y)).is_none());
    }

    #[test]
    fn exact_order_distinguishes_the_decimal_preview() {
        let x = root(from_i64(2)).unwrap();
        let preview = rationals::ratio(
            false,
            naturals::from_u128(14_142_135_623_730_950_488_016_887_242),
            naturals::from_u128(10_u128.pow(28)),
        );
        assert_eq!(
            less_or_equal(&x, rational(preview.clone(), &x)),
            Some(false)
        );
        assert_eq!(less_or_equal(&rational(preview, &x), x), Some(true));
    }

    #[test]
    fn sign_handles_equal_magnitudes_and_workspace_exhaustion() {
        let two = root(from_i64(4)).unwrap();
        let equal = subtract(rational(from_i64(2), &two), &two).unwrap();
        assert_eq!(nonnegative(&equal), Some(true));
        let smaller = subtract(rational(from_i64(1), &two), &two).unwrap();
        assert_eq!(nonnegative(&smaller), Some(false));
        let large = rational(rationals::whole(true, naturals::power_of_two(32767)), &two);
        assert_eq!(nonnegative(&add(large, &two).unwrap()), None);
    }

    #[test]
    fn equivalent_radicals_compare_and_reduce_exactly() {
        let two = root(from_i64(2)).unwrap();
        let eight = root(from_i64(8)).unwrap();
        let twice = add(two.clone(), &two).unwrap();
        assert_eq!(less_or_equal(&twice, eight.clone()), Some(true));
        assert_eq!(less_or_equal(&eight, twice.clone()), Some(true));
        let aligned = rebase(eight, &two).unwrap();
        assert!(same(&aligned.coefficient, &from_i64(2)));
        let product = multiply(aligned, &two).unwrap();
        assert!(same(&product.constant, &from_i64(4)));
        assert!(is_zero(&product.coefficient));
        let half = rebase(two, &root(from_i64(8)).unwrap()).unwrap();
        let fraction = rationals::ratio(false, naturals::one(), naturals::small(2));
        assert!(same(&half.coefficient, &fraction));
    }

    #[test]
    fn unrelated_radicals_still_have_an_order() {
        let two = root(from_i64(2)).unwrap();
        let three = root(from_i64(3)).unwrap();
        assert!(rebase(two.clone(), &three).is_none());
        assert!(rebase(three.clone(), &two).is_none());
        assert_eq!(less_or_equal(&two, three.clone()), Some(true));
        assert_eq!(less_or_equal(&three, two.clone()), Some(false));
        let left = subtract(rational(from_i64(3), &two), &two).unwrap();
        let right = subtract(rational(from_i64(3), &three), &three).unwrap();
        assert_eq!(less_or_equal(&left, right.clone()), Some(false));
        assert_eq!(less_or_equal(&right, left.clone()), Some(true));
        let shifted = add(two.clone(), &rational(from_i64(1), &two)).unwrap();
        assert_eq!(less_or_equal(&three, shifted.clone()), Some(true));
        assert_eq!(less_or_equal(&shifted, three), Some(false));
    }

    #[test]
    fn zero_base_and_short_circuit_decisions() {
        let zero = root(from_i64(0)).unwrap();
        let two = root(from_i64(2)).unwrap();
        let shifted = add(zero.clone(), &rational(from_i64(7), &zero)).unwrap();
        let seven = rebase(shifted, &two).unwrap();
        assert!(is_zero(&seven.coefficient));
        assert!(same(&seven.constant, &from_i64(7)));
        assert!(rebase(two.clone(), &zero).is_none());
        assert_eq!(less_or_equal(&zero, two.clone()), Some(true));
        let large = rational(rationals::whole(true, naturals::power_of_two(32767)), &zero);
        assert_eq!(less_or_equal(&large, two), Some(true));
    }
}
