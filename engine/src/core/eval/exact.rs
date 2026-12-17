//! Exact coefficients are interned as ordinary numeric cells. Each handle
//! belongs to its allocating heap and remains valid as that heap grows.

use super::{cells, heap::Heap};
use crate::math::{biquadratic::Biquadratic, quadratic::Quadratic, rationals::Rational};

/// Indices for a + b√d. A handle identifies a representation, not an equality class.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct StoredQuadratic {
    pub(crate) constant: usize,
    pub(crate) coefficient: usize,
    pub(crate) radicand: usize,
}

/// Indices for a + b√d + (c + f√d)√e. Both terms share d.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct StoredPair {
    pub(crate) base: StoredQuadratic,
    pub(crate) coefficient: usize,
    pub(crate) mixed: usize,
    pub(crate) radicand: usize,
}

fn number(heap: &Heap, id: usize) -> Rational {
    match cells::num_of(heap, id) {
        Some(q) => q,
        None => panic!("BUG: an exact coefficient must be numeric"),
    }
}

pub fn store(heap: &mut Heap, x: Quadratic) -> StoredQuadratic {
    StoredQuadratic {
        constant: cells::value_num(heap, x.constant),
        coefficient: cells::value_num(heap, x.coefficient),
        radicand: cells::value_num(heap, x.radicand),
    }
}

pub fn read(heap: &Heap, x: StoredQuadratic) -> Quadratic {
    Quadratic {
        constant: number(heap, x.constant),
        coefficient: number(heap, x.coefficient),
        radicand: number(heap, x.radicand),
    }
}

pub fn store_pair(heap: &mut Heap, x: Biquadratic) -> StoredPair {
    StoredPair {
        base: store(heap, x.constant),
        coefficient: cells::value_num(heap, x.coefficient.constant),
        mixed: cells::value_num(heap, x.coefficient.coefficient),
        radicand: cells::value_num(heap, x.radicand),
    }
}

pub fn read_pair(heap: &Heap, x: StoredPair) -> Biquadratic {
    let base = read(heap, x.base);
    let coefficient = Quadratic {
        constant: number(heap, x.coefficient),
        coefficient: number(heap, x.mixed),
        radicand: base.radicand.clone(),
    };
    Biquadratic {
        constant: base,
        coefficient,
        radicand: number(heap, x.radicand),
    }
}

/// A certified multiple of 10⁻²⁸, when available for this radical.
pub fn preview(heap: &Heap, id: StoredQuadratic) -> Option<Rational> {
    crate::math::approximate::radical_preview(&read(heap, id))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::math::{approximate, biquadratic, naturals, quadratic, rationals};
    use rationals::{from_i64, is_zero, same};

    #[test]
    fn stored_operands_reconstruct_the_input_after_heap_growth() {
        let mut heap = Heap::new();
        let amount = cells::value_num(&mut heap, from_i64(2));
        let first = quadratic::root(number(&heap, amount)).unwrap();
        let offset = quadratic::rational(from_i64(2), &first);
        let x = store(&mut heap, quadratic::add(first, &offset).unwrap());
        for i in 3..1024 {
            cells::value_num(&mut heap, from_i64(i));
        }
        let second = quadratic::root(number(&heap, amount)).unwrap();
        let y = store(&mut heap, second);
        let difference = quadratic::subtract(read(&heap, x), &offset).unwrap();
        let product = quadratic::multiply(difference, &read(&heap, y)).unwrap();
        assert!(is_zero(&product.coefficient));
        assert_eq!(cells::value_num(&mut heap, product.constant), amount);

        let approximate::Approximation::Value(q) = approximate::sqrt(&from_i64(2)) else {
            panic!("sqrt 2 has a decimal preview");
        };
        let preview = cells::value_num(&mut heap, q);
        let exact = read(&heap, y);
        let rounded = quadratic::rational(number(&heap, preview), &exact);
        assert_eq!(quadratic::less_or_equal(&exact, rounded), Some(false));
    }

    #[test]
    fn stored_conjugates_share_coefficients_and_cancel() {
        let mut heap = Heap::new();
        let x = quadratic::root(from_i64(2)).unwrap();
        let y = quadratic::root(from_i64(3)).unwrap();
        let plus = store_pair(&mut heap, biquadratic::pair(&x, &y, false).unwrap());
        let minus = store_pair(&mut heap, biquadratic::pair(&x, &y, true).unwrap());
        assert_eq!(plus.base.radicand, minus.base.radicand);
        assert_eq!(plus.radicand, minus.radicand);
        assert_ne!(plus.coefficient, minus.coefficient);
        let product =
            biquadratic::multiply(&read_pair(&heap, plus), &read_pair(&heap, minus)).unwrap();
        let value = biquadratic::reduce(&product).unwrap();
        assert!(is_zero(&value.coefficient));
        assert!(same(&value.constant, &from_i64(-1)));
        let before = heap.cells.len();
        let copy = read_pair(&heap, plus);
        let again = store_pair(&mut heap, copy);
        assert_eq!(again.coefficient, plus.coefficient);
        assert_eq!(heap.cells.len(), before);
    }

    #[test]
    fn large_fractional_bases_and_mixed_terms_survive_interning() {
        let mut heap = Heap::new();
        let big = naturals::power_of_two(32767);
        let d = rationals::ratio(false, naturals::one(), big.clone());
        let e = rationals::whole(false, big);
        let x = quadratic::root(d.clone()).unwrap();
        let y = quadratic::root(e.clone()).unwrap();
        let sum = biquadratic::pair(&x, &y, false).unwrap();
        let zero = quadratic::rational(from_i64(0), &y);
        let first = biquadratic::pair(&x, &zero, false).unwrap();
        let product = biquadratic::multiply(&sum, &first).unwrap();
        let id = store_pair(&mut heap, product);
        let stored = read_pair(&heap, id);
        let (a, b, outer) = biquadratic::parts(&stored);
        assert!(same(&a.constant, &d));
        assert!(same(quadratic::radicand(a), &d));
        assert!(same(quadratic::radicand(b), &d));
        assert!(same(&b.coefficient, &from_i64(1)));
        assert!(same(outer, &e));
    }
}
