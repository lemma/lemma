//! Exact comparison of two values containing up to two roots each.
//! For a + b√d with opposite signs, compare a² and b²d in the lower
//! field. Each descent eliminates one root, even for dependent bases.
//! Temporary fractions are not stored results and can exceed the result limit.

use super::biquadratic::Biquadratic;
use super::orders::Order;
use super::quadratic::{self, Quadratic, SquareRoot};
use super::rationals::{self, Rational};

fn reverse(s: Order) -> Order {
    match s {
        Order::Less => Order::Greater,
        Order::Equal => Order::Equal,
        Order::Greater => Order::Less,
    }
}

mod base {
    use super::*;
    pub(super) fn add(a: &Rational, b: &Rational) -> Rational {
        let p = rationals::parts(b);
        rationals::sum_for_order(&rationals::parts(a), &p, p.negative)
    }
    pub(super) fn sub(a: &Rational, b: &Rational) -> Rational {
        let p = rationals::parts(b);
        rationals::sum_for_order(&rationals::parts(a), &p, !p.negative)
    }
    pub(super) fn mul(a: &Rational, b: &Rational) -> Rational {
        rationals::product_for_order(&rationals::parts(a), &rationals::parts(b))
    }
    pub(super) fn sign(a: &Rational) -> Order {
        rationals::compare(a, &rationals::zero())
    }
    pub(super) use mul as scale;
}

macro_rules! add_rule {
    (third, $ty:ident, $lower:ident) => {};
    ($name:ident, $ty:ident, $lower:ident) => {
        pub(super) fn add(a: &$ty, b: &$ty) -> $ty {
            $ty {
                constant: $lower::add(&a.constant, &b.constant),
                coefficient: $lower::add(&a.coefficient, &b.coefficient),
                radicand: a.radicand.clone(),
            }
        }
    };
}

macro_rules! extension {
    ($name:ident, $ty:ident, $lower:ident) => {
        mod $name {
            use super::*;
            add_rule!($name, $ty, $lower);
            pub(super) fn sub(a: &$ty, b: &$ty) -> $ty {
                $ty {
                    constant: $lower::sub(&a.constant, &b.constant),
                    coefficient: $lower::sub(&a.coefficient, &b.coefficient),
                    radicand: a.radicand.clone(),
                }
            }
            pub(super) fn scale(a: &$ty, d: &Rational) -> $ty {
                $ty {
                    constant: $lower::scale(&a.constant, d),
                    coefficient: $lower::scale(&a.coefficient, d),
                    radicand: a.radicand.clone(),
                }
            }
            pub(super) fn mul(a: &$ty, b: &$ty) -> $ty {
                let mixed = $lower::mul(&a.coefficient, &b.coefficient);
                $ty {
                    constant: $lower::add(
                        &$lower::mul(&a.constant, &b.constant),
                        &$lower::scale(&mixed, &a.radicand),
                    ),
                    coefficient: $lower::add(
                        &$lower::mul(&a.constant, &b.coefficient),
                        &$lower::mul(&a.coefficient, &b.constant),
                    ),
                    radicand: a.radicand.clone(),
                }
            }
            sign_rule!(pub(super), $ty, $lower);
        }
    };
}

macro_rules! sign_rule {
    ($vis:vis, $ty:ident, $lower:ident) => {
        $vis fn sign(x: &$ty) -> Order {
            let a = $lower::sign(&x.constant);
            if rationals::is_zero(&x.radicand) {
                return a;
            }
            let b = $lower::sign(&x.coefficient);
            match (a, b) {
                (Order::Equal, _) => b,
                (_, Order::Equal) => a,
                (Order::Less, Order::Less) | (Order::Greater, Order::Greater) => a,
                _ => {
                    let p = $lower::mul(&x.constant, &x.constant);
                    let q = $lower::mul(&x.coefficient, &x.coefficient);
                    let diff = $lower::sub(&p, &$lower::scale(&q, &x.radicand));
                    let order = $lower::sign(&diff);
                    if matches!(a, Order::Less) {
                        reverse(order)
                    } else {
                        order
                    }
                }
            }
        }
    };
}

extension!(first, Quadratic, base);
extension!(second, Biquadratic, first);

struct Third {
    constant: Biquadratic,
    coefficient: Biquadratic,
    radicand: Rational,
}
extension!(third, Third, second);

struct Difference {
    constant: Third,
    coefficient: Third,
    radicand: Rational,
}
sign_rule!(, Difference, third);

fn lift(q: Rational, basis: &Biquadratic) -> Biquadratic {
    Biquadratic {
        constant: quadratic::rational(q, &basis.constant),
        coefficient: quadratic::rational(rationals::zero(), &basis.constant),
        radicand: basis.radicand.clone(),
    }
}

fn subtract(a: &Biquadratic, b: &Quadratic) -> Third {
    Third {
        constant: second::sub(a, &lift(b.constant.clone(), a)),
        coefficient: lift(rationals::negate(&b.coefficient), a),
        radicand: b.radicand.clone(),
    }
}

pub fn compare(a: &Biquadratic, b: &Biquadratic) -> Order {
    sign(&Difference {
        constant: subtract(a, &b.constant),
        coefficient: subtract(&lift(rationals::zero(), a), &b.coefficient),
        radicand: b.radicand.clone(),
    })
}

pub fn single(x: &Quadratic) -> Biquadratic {
    Biquadratic {
        constant: x.clone(),
        coefficient: quadratic::rational(rationals::zero(), x),
        radicand: rationals::zero(),
    }
}

fn rational_term(c: &Rational, d: &Rational) -> Rational {
    if rationals::is_zero(c) {
        return rationals::zero();
    }
    match quadratic::square_root(d) {
        SquareRoot::Rational(r) => base::mul(c, &r),
        SquareRoot::Radical(_) => rationals::zero(),
        SquareRoot::OutsideDomain => panic!("BUG: a stored root has a nonnegative radicand"),
    }
}

// The rational component is independent of basis, including when two
// irrational roots have a rational product.
fn rational_part(x: &Biquadratic) -> Rational {
    let a = &x.constant;
    let b = &x.coefficient;
    let left = base::add(&a.constant, &rational_term(&a.coefficient, &a.radicand));
    let right = base::add(
        &rational_term(&b.constant, &x.radicand),
        &rational_term(&b.coefficient, &base::mul(&a.radicand, &x.radicand)),
    );
    base::add(&left, &right)
}

/// The rational component is the only possible rational value. Test the
/// remainder exactly, including cancellation between dependent roots.
pub fn as_rational(x: &Biquadratic) -> Option<Rational> {
    let q = rational_part(x);
    let remainder = second::sub(x, &lift(q.clone(), x));
    match second::sign(&remainder) {
        Order::Equal => Some(q),
        Order::Less | Order::Greater => None,
    }
}

pub fn key(x: &Biquadratic) -> (Rational, Rational) {
    let mean = rational_part(x);
    let centered = second::sub(x, &lift(mean.clone(), x));
    (mean, rational_part(&second::mul(&centered, &centered)))
}
