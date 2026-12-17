//! Arithmetic with two ordered square roots. The coefficients of the
//! second root live in the first root's basis, including the mixed term.

use super::quadratic::{self, Quadratic};
use super::rationals::{self, Rational};

/// The value constant + coefficient × √radicand.
#[derive(Clone)]
pub struct Biquadratic {
    pub(crate) constant: Quadratic,
    pub(crate) coefficient: Quadratic,
    pub(crate) radicand: Rational,
}

pub fn parts(x: &Biquadratic) -> (&Quadratic, &Quadratic, &Rational) {
    (&x.constant, &x.coefficient, &x.radicand)
}

/// Combine two numbers without requiring a rational ratio of their roots.
pub fn pair(x: &Quadratic, y: &Quadratic, subtract: bool) -> Option<Biquadratic> {
    let offset = quadratic::rational(y.constant.clone(), x);
    let constant = if subtract {
        quadratic::subtract(x.clone(), &offset)
    } else {
        quadratic::add(x.clone(), &offset)
    };
    match constant {
        None => None,
        Some(a) => {
            let k = if subtract {
                rationals::negate(&y.coefficient)
            } else {
                y.coefficient.clone()
            };
            let b = quadratic::rational(k, &a);
            Some(Biquadratic {
                constant: a,
                coefficient: b,
                radicand: quadratic::radicand(y).clone(),
            })
        }
    }
}

fn sum(x: Option<Quadratic>, y: Option<Quadratic>) -> Option<Quadratic> {
    match (x, y) {
        (Some(a), Some(b)) => quadratic::add(a, &b),
        _ => None,
    }
}

fn scale(x: Option<Quadratic>, d: &Rational) -> Option<Quadratic> {
    match x {
        None => None,
        Some(a) => {
            let factor = quadratic::rational(d.clone(), &a);
            quadratic::multiply(a, &factor)
        }
    }
}

/// Multiply in a common ordered basis. An unavailable reduction leaves
/// the exact operands for the caller to retain.
pub fn multiply(x: &Biquadratic, y: &Biquadratic) -> Option<Biquadratic> {
    if !rationals::same(&x.radicand, &y.radicand) {
        return None;
    }
    let constant = sum(
        quadratic::multiply(x.constant.clone(), &y.constant),
        scale(
            quadratic::multiply(x.coefficient.clone(), &y.coefficient),
            &x.radicand,
        ),
    );
    let coefficient = sum(
        quadratic::multiply(x.constant.clone(), &y.coefficient),
        quadratic::multiply(x.coefficient.clone(), &y.constant),
    );
    match (constant, coefficient) {
        (Some(a), Some(b)) => Some(Biquadratic {
            constant: a,
            coefficient: b,
            radicand: x.radicand.clone(),
        }),
        _ => None,
    }
}

/// Drop the second basis when its term vanishes coefficient by coefficient.
pub fn reduce(x: &Biquadratic) -> Option<&Quadratic> {
    if rationals::is_zero(&x.radicand)
        || (rationals::is_zero(&x.coefficient.constant)
            && rationals::is_zero(&x.coefficient.coefficient))
    {
        Some(&x.constant)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::math::naturals;
    use quadratic::root;
    use rationals::{from_i64, is_zero, same};

    #[test]
    fn conjugates_reconstruct_the_difference_of_radicands() {
        let x = root(from_i64(2)).unwrap();
        let y = root(from_i64(3)).unwrap();
        let plus = pair(&x, &y, false).unwrap();
        let minus = pair(&x, &y, true).unwrap();
        let (a, b, d) = parts(&minus);
        assert!(same(quadratic::radicand(a), &from_i64(2)));
        assert!(same(&a.coefficient, &from_i64(1)));
        assert!(same(&b.constant, &from_i64(-1)));
        assert!(same(d, &from_i64(3)));
        assert!(reduce(&plus).is_none());
        assert!(reduce(&minus).is_none());
        let product = multiply(&plus, &minus).unwrap();
        let result = reduce(&product).unwrap();
        assert!(same(&result.constant, &from_i64(-1)));
        assert!(is_zero(&result.coefficient));
    }

    #[test]
    fn squaring_a_sum_keeps_the_mixed_term() {
        let x = root(from_i64(2)).unwrap();
        let y = root(from_i64(3)).unwrap();
        let plus = pair(&x, &y, false).unwrap();
        let squared = multiply(&plus, &plus).unwrap();
        assert!(reduce(&squared).is_none());
        let (a, b, d) = parts(&squared);
        assert!(same(&a.constant, &from_i64(5)));
        assert!(is_zero(&a.coefficient));
        assert!(is_zero(&b.constant));
        assert!(same(&b.coefficient, &from_i64(2)));
        assert!(same(d, &from_i64(3)));
    }

    #[test]
    fn mixed_products_require_the_same_ordered_bases() {
        let x = root(from_i64(2)).unwrap();
        let y = root(from_i64(3)).unwrap();
        let z = root(from_i64(5)).unwrap();
        let xy = pair(&x, &y, false).unwrap();
        let zy = pair(&z, &y, true).unwrap();
        let xz = pair(&x, &z, true).unwrap();
        assert!(multiply(&xy, &zy).is_none());
        assert!(multiply(&xy, &xz).is_none());
    }

    #[test]
    fn a_zero_radicand_drops_without_erasing_the_offset() {
        let x = root(from_i64(2)).unwrap();
        let zero = root(from_i64(0)).unwrap();
        let y = quadratic::add(quadratic::rational(from_i64(7), &zero), &zero).unwrap();
        let minus = pair(&x, &y, true).unwrap();
        let reduced = reduce(&minus).unwrap();
        assert!(same(&reduced.constant, &from_i64(-7)));
        assert!(same(&reduced.coefficient, &from_i64(1)));
    }

    #[test]
    fn conjugates_require_the_reduced_difference_to_fit() {
        let big = naturals::power_of_two(32767);
        let x = root(rationals::whole(false, big.clone())).unwrap();
        let plus = pair(&x, &x, false).unwrap();
        let minus = pair(&x, &x, true).unwrap();
        let product = multiply(&plus, &minus).unwrap();
        let reduced = reduce(&product).unwrap();
        assert!(is_zero(&reduced.constant));
        assert!(is_zero(&reduced.coefficient));
        let y = root(rationals::ratio(false, naturals::one(), big)).unwrap();
        let plus = pair(&x, &y, false).unwrap();
        let minus = pair(&x, &y, true).unwrap();
        assert!(multiply(&plus, &minus).is_none());
    }
}
